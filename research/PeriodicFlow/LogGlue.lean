import PeriodicFlow.Glue
import PeriodicFlow.LogLocal

/-! Join two Galerkin paths at the same spherical cutoff. At the
join the projected forcing is continuous because the velocities match. -/
namespace PeriodicFlow
open Set

variable {N T U : ℝ} {Z : Spectrum} {z g w f : ℝ → Spectrum}

theorem LogCut.shorten (cut : LogCut N T Z z g) (ht : U ≤ T) : LogCut N U Z z g := by
  have sub := Icc_subset_Icc (le_refl (0:ℝ)) ht
  have off := fun s hs => cut.support s (sub hs)
  have src := fun s hs => cut.source s (sub hs)
  refine ⟨log_path (fun k => (cut.path.reg.cont k).mono sub) off src ?_,off,cut.init,src⟩
  exact fun k s hs => cut.path.eqn k s (Ioo_subset_Ioo le_rfl ht hs)

private theorem zero_mode (cut : LogCut N T Z z g) (hn : 0 < N) (ht : 0 < T) :
    z T 0 = 0 := by
  apply heat_zero_mode (z := fun s => z s 0) ht.le (frequency 0 ^ 2)
    (cut.path.reg.cont 0) (by simp [cut.init,inverseWeight,frequency_zero])
  intro s hs
  have hg : g s 0 = 0 := by
    rw [cut.source s (Ioo_subset_Icc_self hs) 0]
    simp [frequency_zero,hn.le,flux,bilinear,weightedPair]
  simpa only [hg,zero_sub] using cut.path.eqn 0 s hs

private theorem matching (first : LogCut N T Z z g)
    (second : LogCut N U (velocity frequency (z T)) w f)
    (hn : 0 < N) (ht : 0 < T) : z T = w 0 := by
  funext k
  rw [second.init]
  by_cases keep : frequency k ≤ N
  · rw [ite_eq_left keep,inverseWeight,velocity]
    by_cases zero : k = 0
    · simp [zero,zero_mode first hn ht]
    rw [frequency, inv_smul_smul₀ (mt (ref_length_zero k).mp zero)]
  rw [ite_eq_right keep,first.support T (right_mem_Icc.mpr ht.le) k (lt_of_not_ge keep)]

theorem LogCut.glue (first : LogCut N T Z z g)
    (second : LogCut N U (velocity frequency (z T)) w f)
    (hn : 0 < N) (ht : 0 < T) (hu : 0 < U) :
    ∃ a b, LogCut N (T+U) Z a b := by
  have he := matching first second hn ht
  have hf : g T = f 0 := by
    funext k
    rw [first.source T (right_mem_Icc.mpr ht.le),second.source 0 (left_mem_Icc.mpr hu.le),he]
  have hz := join_regular ht.le hu.le first.path.reg second.path.reg he
  have hg := join_regular ht.le hu.le first.path.forcing second.path.forcing hf
  let a := joinPath T z w
  let b := joinPath T g f
  have shift (s : ℝ) (hs : s ∈ Icc (0:ℝ) (T+U)) (right : T ≤ s) :
      s - T ∈ Icc (0:ℝ) U :=
    ⟨sub_nonneg.mpr right,sub_le_iff_le_add.mpr (by rw [add_comm]; exact hs.2)⟩
  have off (s : ℝ) (hs : s ∈ Icc (0:ℝ) (T+U)) (k : RefGrid) (hk : N < frequency k) :
      a s k = 0 := by
    unfold a
    rcases le_total s T with left|right
    · rw [join_left left,first.support s ⟨hs.1,left⟩ k hk]
    rw [join_right he right,second.support _ (shift _ hs right) k hk]
  have src (s : ℝ) (hs : s ∈ Icc (0:ℝ) (T+U)) (k : RefGrid) :
      b s k = if frequency k ≤ N then flux refDirection (velocity frequency (a s)) k else 0 := by
    unfold a b
    rcases le_total s T with left|right
    · rw [join_left left,join_left left,first.source s ⟨hs.1,left⟩]
    rw [join_right he right,join_right hf right,second.source _ (shift _ hs right)]
  refine ⟨a,b,⟨log_path hz.cont off src ?_,off,?_,src⟩⟩
  · intro k s hs
    let rhs := fun r => b r k - frequency k ^ 2 • a r k
    have hl (t : ℝ) (h : t ∈ Ioo (0:ℝ) T) :
        HasDerivAt (fun r => a r k) (rhs t) t := by
      unfold rhs a b
      rw [join_left h.2.le,join_left h.2.le]
      apply (first.path.eqn k t h).congr_of_eventuallyEq
      exact Filter.eventually_of_mem (Iio_mem_nhds h.2)
        (fun r hr => congrFun (join_left (le_of_lt hr)) k)
    have hr (t : ℝ) (h : t ∈ Ioo T (T+U)) :
        HasDerivAt (fun r => a r k) (rhs t) t := by
      unfold rhs a b
      rw [join_right hf h.1.le,join_right he h.1.le]
      have hshift : t - T ∈ Ioo (0:ℝ) U :=
        ⟨sub_pos.mpr h.1,sub_lt_iff_lt_add.mpr (by rw [add_comm]; exact h.2)⟩
      have d := (second.path.eqn k _ hshift).scomp t ((hasDerivAt_id' t).sub_const T)
      rw [one_smul] at d
      apply d.congr_of_eventuallyEq
      exact Filter.eventually_of_mem (Ioi_mem_nhds h.1)
        (fun r hr => congrFun (join_right he (le_of_lt hr)) k)
    rcases lt_trichotomy s T with l|e|r
    · exact hl s ⟨hs.1,l⟩
    · subst s
      have cont : ContinuousOn rhs (Icc 0 (T+U)) :=
        (hg.cont k).sub ((hz.cont k).const_smul (frequency k ^ 2))
      exact join_derivative ht hu (hz.cont k) cont hl hr
    exact hr s ⟨r,hs.2⟩
  intro k
  unfold a
  rw [join_left ht.le,first.init]

end PeriodicFlow
