import PeriodicFlow.Galerkin
import PeriodicFlow.LogFinite
import PeriodicFlow.Picard

/-! A spherical Galerkin solution exists on a uniform short interval.
Zeroing the frequency outside the cut suppresses both terms in the
velocity Duhamel step and keeps the full lattice contraction bound. -/
noncomputable section
namespace PeriodicFlow
open Set

def logProject (N : ℝ) (Z : Spectrum) : Spectrum :=
  fun k => if frequency k ≤ N then Z k else 0

variable {N T : ℝ} {Z : Spectrum} {z g : ℝ → Spectrum}

theorem log_project_data (data : PhysicalData Z) : PhysicalData (logProject N Z) := by
  constructor
  · intro j
    let S := (log_finite N).toFinset
    apply summable_of_ne_finset_zero (s := S)
    intro k hk
    simp [logProject,show ¬ frequency k ≤ N by simpa [S] using hk]
  · intro k j
    have neg : frequency (-k) = frequency k := by
      have eq : refVector (-k) = -refVector k := by ext; simp [refVector]
      rw [frequency,eq,norm_neg,frequency]
    by_cases keep : frequency k ≤ N <;> simp [logProject,neg,keep,data.real k j]
  · intro k
    by_cases keep : frequency k ≤ N <;> simp [logProject,keep,data.div k]
  · simp [logProject,data.mean]

theorem log_project_mass (data : PhysicalData Z) : mass (logProject N Z) ≤ mass Z := by
  have a : Summable fun k => ‖logProject N Z k‖ := by
    simpa using (log_project_data (N := N) data).rapid 0
  have b : Summable fun k => ‖Z k‖ := by simpa using data.rapid 0
  apply a.tsum_le_tsum _ b
  intro k
  by_cases keep : frequency k ≤ N <;> simp [logProject,keep]

theorem log_regular_on (cont : ∀ k, ContinuousOn (fun s => z s k) (Icc 0 T))
    (off : ∀ s ∈ Icc (0:ℝ) T, ∀ k, N < frequency k → z s k = 0) : Regular T z := by
  let S := (log_finite N).toFinset
  choose b bound using fun k => (isCompact_Icc (a := 0) (b := T)).exists_bound_of_continuousOn
    (cont k)
  refine ⟨cont,fun k => if k ∈ S then |b k| else 0,
    fun k => by dsimp only; split <;> first | exact abs_nonneg _ | exact le_rfl, ?_, ?_⟩
  · exact summable_of_ne_finset_zero (s := S) fun k hk => ite_eq_right hk
  intro t ht k
  dsimp only
  split
  · exact (bound k t ht).trans (le_abs_self _)
  next hk => rw [off t ht k (by simpa [S] using hk),norm_zero]

private def logRate (N : ℝ) (k : RefGrid) :=
  if frequency k ≤ N then frequency k else 0

theorem log_path (hc : ∀ k, ContinuousOn (fun s => z s k) (Icc 0 T))
    (off : ∀ s ∈ Icc (0:ℝ) T, ∀ k, N < frequency k → z s k = 0)
    (src : ∀ s ∈ Icc (0:ℝ) T, ∀ k, g s k =
      if frequency k ≤ N then flux refDirection (velocity frequency (z s)) k else 0)
    (deriv : ∀ k, ∀ s ∈ Ioo (0:ℝ) T, HasDerivAt (fun t => z t k)
      (g s k - frequency k ^ 2 • z s k) s) : ResidualPath T z g := by
  have vel : Regular T (fun s => velocity frequency (z s)) :=
    log_regular_on (N := N) (fun k => (hc k).const_smul (frequency k))
      (by intro s hs k hk; rw [velocity,off s hs k hk,smul_zero])
  refine ⟨log_regular_on hc off,vel,log_regular_on (N := N)
    (fun k => (hc k).const_smul (frequency k ^ 2)) ?_,log_regular_on (N := N) ?_ ?_,deriv⟩
  · intro s hs k hk
    rw [off s hs k hk,smul_zero]
  · intro k
    by_cases keep : frequency k ≤ N
    · exact ((vel.accel refDirection ref_direction_unit).cont k).congr
        (fun s hs => by rw [src s hs,ite_eq_left keep])
    exact continuousOn_const.congr (f := fun _ => (0 : RefSpace))
      (fun s hs => by rw [src s hs,ite_eq_right keep])
  intro s hs k hk
  rw [src s hs,ite_eq_right (not_le.mpr hk)]

/-- The step size depends on the full initial velocity mass only.
It is uniform over all spherical cutoffs. -/
theorem log_local (data : PhysicalData Z) (hn : 0 < N) (ht : 0 ≤ T)
    (small : Real.sqrt T * (mass Z + 1) ≤ 1/8) : ∃ z g, LogCut N T Z z g := by
  let U := logProject N Z
  have rate : ∀ k, 0 ≤ logRate N k := by
    intro k
    unfold logRate
    split
    · exact frequency_nonneg _
    · exact le_rfl
  have sum : Summable fun k => ‖U k‖ := by
    simpa [U] using (log_project_data (N := N) data).rapid 0
  have cap := (mul_le_mul_of_nonneg_left (add_le_add_left (log_project_mass
    (N := N) data) 1) (Real.sqrt_nonneg T)).trans small
  obtain ⟨a,reg,fix⟩ := local_fixed_point refDirection (logRate N) U T
    ref_direction_unit rate ht sum cap
  let z := fun s => inverseWeight (a s)
  let g := fun s => logProject N (flux refDirection (velocity frequency (z s)))
  have offA (s : ℝ) (hs : s ∈ Icc (0:ℝ) T) (k : RefGrid) (hk : N < frequency k) :
      a s k = 0 := by
    rw [fix k s hs]
    simp [damped,logRate,U,logProject,not_le.mpr hk]
  have off (s : ℝ) (hs : s ∈ Icc (0:ℝ) T) (k : RefGrid) (hk : N < frequency k) :
      z s k = 0 := by simp [z,inverseWeight,offA s hs k hk]
  have vel (s : ℝ) (hs : s ∈ Icc (0:ℝ) T) : velocity frequency (z s) = a s := by
    funext k
    by_cases zero : k = 0
    · subst k
      rw [velocity,frequency_zero,zero_smul,fix 0 s hs]
      simp [damped,logRate,U,logProject,data.mean,frequency_zero,hn.le]
    rw [velocity,show z s = inverseWeight (a s) from rfl,inverseWeight,
      frequency,smul_inv_smul₀ (mt (ref_length_zero k).mp zero)]
  have source : ∀ s ∈ Icc (0:ℝ) T, ∀ k, g s k =
      if frequency k ≤ N then flux refDirection (velocity frequency (z s)) k else 0 :=
    fun _ _ _ => rfl
  refine ⟨z,g,⟨log_path (fun k => (reg.cont k).const_smul (frequency k)⁻¹) off source ?_,
    off,?_,source⟩⟩
  · intro k s hs
    have mem := Ioo_subset_Icc_self hs
    have hd := damped_deriv (logRate N k) (U k) hs
      ((reg.accel refDirection ref_direction_unit).cont k)
    rw [← fix k s mem] at hd
    have da : HasDerivAt (fun t => a t k)
        (logRate N k • flux refDirection (a s) k - logRate N k ^ 2 • a s k) s :=
      hd.congr_of_eventuallyEq (Filter.eventually_of_mem (Icc_mem_nhds hs.1 hs.2)
        (fun t ht' => fix k t ht'))
    have dz := da.const_smul (frequency k)⁻¹
    rw [source s mem k,vel s mem]
    by_cases keep : frequency k ≤ N
    · rw [ite_eq_left keep]
      by_cases zero : k = 0
      · subst k
        simpa [z,inverseWeight,frequency_zero,flux,bilinear,weightedPair] using
          hasDerivAt_const s (0 : RefSpace)
      rw [logRate,ite_eq_left keep,smul_sub,inv_smul_smul₀
        (show frequency k ≠ 0 from mt (ref_length_zero k).mp zero),smul_comm] at dz
      exact dz
    rw [ite_eq_right keep,off s mem k (lt_of_not_ge keep),smul_zero,sub_zero]
    simp only [logRate,ite_eq_right keep,zero_pow (by decide : 2 ≠ 0),zero_smul,
      sub_zero,smul_zero] at dz
    exact dz
  intro k
  by_cases keep : frequency k ≤ N <;>
    simp [z,inverseWeight,fix k 0 (left_mem_Icc.mpr ht),damped_zero,U,logProject,keep]

end PeriodicFlow
