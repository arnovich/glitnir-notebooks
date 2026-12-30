import PeriodicFlow.TriadChain
import PeriodicFlow.TriadDurationMode
import PeriodicFlow.TriadDurationPair

/-! Any fixed number of high-frequency diffusion times can carry a
whole chain of near-sharp, forward transfers. The fields vary with n
and the guaranteed time in physical units is C/n². -/
namespace PeriodicFlow
open Set

/-- All links persist on a common time window. The lower bound on
the participating amplitudes is allowed to be small when C is large. -/
def durationChain (n L : ℕ) (a C : ℝ) : Prop :=
  let Z := triadChainData n L
  let K := 2*(n + (L:ℝ) + 1)
  let S := window (2*((L:ℝ)+2))
  let T := C/(n:ℝ)^2
  let q := triadChainMode n
  let persist := fun V : ℝ → Spectrum => ∀ t ∈ Icc (0:ℝ) T, ∀ j < L,
    let k := q (j+1)
    let l := q j
    durationSharp a K k l (V t) ∧
      Real.exp (-(16*C))/2 ≤ ‖V t k‖ ∧ Real.exp (-(16*C))/2 ≤ ‖V t (k-l)‖ ∧
      Real.exp (-(16*C))/2 ≤ ‖V t l‖
  PhysicalData Z ∧ mass Z ≤ 2*((L:ℝ)+2) ∧ 0 < T ∧ T < S ∧
    (∀ j < L, q (j+1) - q j = axisKey 0 1 ∧ (n:ℝ) ≤ frequency (q j) ∧
      frequency (q j) < frequency (q (j+1)) ∧ frequency (q (j+1)) ≤ K ∧ K ≤ 4*(n:ℝ)) ∧
    (∃ v p, LogSlab (field Z) S v p ∧ persist (fun t => coefficient (v t))) ∧
    (∀ N ≥ K, ∀ u f, LogCut N T Z u f → persist (fun t => velocity frequency (u t)))

private theorem small_drift {n t C r M E ε : ℝ}
    (hn : 0 < n) (ht : t ∈ Icc (0:ℝ) (C/n^2))
    (hr : 0 ≤ r) (cap : r ≤ 4*n) (hm : 0 ≤ M) (massLe : M ≤ E)
    (drift : Real.exp (16*C)*4*E^2*C ≤ ε*n) :
    r^2*t ≤ 16*C ∧ Real.exp (r^2*t)*r*M^2*t ≤ ε := by
  have work := (le_div_iff₀ (by positivity : 0 < n^2)).mp ht.2
  have time : r^2*t ≤ 16*C := by
    linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr cap 2) ht.1,work]
  have he := hm.trans massLe
  have ht0 := ht.1
  refine ⟨time,?_⟩
  calc
    _ ≤ Real.exp (16*C)*(4*n)*E^2*t := by gcongr
    _ ≤ ε := by
      apply le_of_mul_le_mul_right _ hn
      linarith only [drift,mul_le_mul_of_nonneg_left work
        (show 0 ≤ Real.exp (16*C)*4*E^2 by positivity)]

private theorem amp {x y : RefSpace} {r C ε : ℝ}
    (small : r ≤ 16*C) (size : ‖y‖ = 1) (he : ε ≤ 1/2)
    (drift : ‖Real.exp r • x - y‖ ≤ ε) : Real.exp (-(16*C))/2 ≤ ‖x‖ := by
  have tri := norm_le_norm_sub_add y (Real.exp r • x)
  rw [norm_sub_rev,norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le,size] at tri
  rw [Real.exp_neg,inv_eq_one_div,div_right_comm,div_le_iff₀ (Real.exp_pos _)]
  linarith only [drift,tri,he,mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr small) (norm_nonneg x)]

theorem triad_duration_at {n L : ℕ} {a C : ℝ} (ha : 0 ≤ a) (ha' : a < 1) (hc : 0 < C)
    (hn : 0 < n) (wide : (L:ℝ)+1 ≤ n) (room : (1+a)/2 * (n + (L:ℝ) + 1) < n)
    (drift : Real.exp (16*C)*4*(2*((L:ℝ)+2))^2*C ≤ (1-a)/80*n)
    (fit : C/(n:ℝ)^2 < window (2*((L:ℝ)+2))) :
    durationChain n L a C := by
  let M := 2*((L:ℝ)+2)
  let ε := (1-a)/80
  let b := (1+a)/2
  let Z := triadChainData n L
  let K := 2*(n + (L:ℝ) + 1)
  let S := window M
  let T := C/(n:ℝ)^2
  let q := triadChainMode n
  obtain ⟨data,massLe,unit,links⟩ :=
    triad_chain_at (show 0 ≤ b by unfold b; positivity) hn room
  have pos : 0 < (n:ℝ) := by exact_mod_cast hn
  have time : 0 < T := by unfold T; positivity
  have width : K ≤ 4*(n:ℝ) := by unfold K; linarith only [wide]
  have short : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have base : 1 ≤ K := by unfold K; linarith only [wide,short,Nat.cast_nonneg (α := ℝ) L]
  have he : 0 ≤ ε := by unfold ε; linarith
  have he' : ε ≤ 1/2 := by unfold ε; linarith
  have stable (t : ℝ) (ht : t ∈ Icc (0:ℝ) T) (V : Spectrum)
      (step : ∀ i, frequency i ≤ K → ‖Real.exp (frequency i ^ 2 * t) • V i - Z i‖ ≤
        Real.exp (frequency i ^ 2 * t) * frequency i * mass Z ^ 2 * t)
      (j : ℕ) (hj : j < L) :
      let k := q (j+1)
      let l := q j
      durationSharp a K k l V ∧
        Real.exp (-(16*C))/2 ≤ ‖V k‖ ∧ Real.exp (-(16*C))/2 ≤ ‖V (k-l)‖ ∧
        Real.exp (-(16*C))/2 ≤ ‖V l‖ := by
    let k := q (j+1)
    let l := q j
    let c := fun i => Real.exp (frequency i ^ 2 * t)
    have close (i : RefGrid) (keep : frequency i ≤ K) :
        frequency i ^ 2 * t ≤ 16*C ∧ ‖c i • V i - Z i‖ ≤ ε := by
      have work := small_drift pos ht (frequency_nonneg i) (keep.trans width)
        (mass_nonneg Z) massLe drift
      exact ⟨work.1,(step i keep).trans work.2⟩
    obtain ⟨diff,lo,lt,top,nk,np,nl,_,init⟩ := links j hj
    have unit' : frequency (k-l) = 1 := diff ▸ unit
    have np' : ‖Z (k-l)‖ = 1 := by rw [show k-l = _ from diff]; exact np
    have x := close k top
    have y := close l (lt.le.trans top)
    have z := close (k-l) (unit'.le.trans base)
    dsimp only
    refine ⟨duration_rescale c (fun _ => Real.exp_pos _) ?_,amp x.1 nk he' x.2,
      amp z.1 np' he' z.2,amp y.1 nl he' y.2⟩
    refine duration_pair (Z := Z) (b := b) ha ha'.le he (by linarith)
      (by unfold ε b; linarith) unit' (short.trans lo) lt top nk np' nl ?_ x.2 z.2 y.2
    simpa only [unit,nk,np,nl,one_mul,mul_one] using init
  refine ⟨data,massLe,time,fit,?_,?_,?_⟩
  · intro j hj
    obtain ⟨diff,lo,lt,top,_⟩ := links j hj
    exact ⟨diff,lo,lt,top,width⟩
  · have inv := inverse_data (w := Z) (x := mass (inverseWeight Z))
      ⟨data.rapid,data.real,data.div,data.mean,le_rfl⟩
    have recover : velocity frequency (inverseWeight Z) = Z := by
      funext i
      by_cases zero : i = 0
      · simp [zero,velocity,inverseWeight,data.mean,Z]
      exact smul_inv_smul₀ (mt (ref_length_zero i).mp zero) _
    obtain ⟨hs,bound⟩ := window_spec (show 0 ≤ M by unfold M; positivity)
    have size : Real.sqrt S * (mass (velocity frequency (inverseWeight Z)) + 1) ≤ 1/8 := by
      rw [recover]
      exact (mul_le_mul_of_nonneg_left (add_le_add_left massLe 1) (Real.sqrt_nonneg _)).trans bound
    obtain ⟨u,seg,start⟩ := launch (inverseWeight Z) S inv.rapid hs size
    have slab := log_slab data hs seg start
    exact ⟨_,_,slab,fun t ht => stable t ht _ (fun i _ =>
      duration_mode data slab ⟨ht.1,ht.2.trans_lt fit⟩ i)⟩
  intro N high u f cut t ht
  exact stable t ht _ (fun i keep =>
    duration_mode_cut data cut (zero_lt_one.trans_le (base.trans high)) ht i (keep.trans high))

theorem triad_duration_chain {a C : ℝ} (ha : 0 ≤ a) (ha' : a < 1) (hc : 0 < C) (B : ℝ) (L : ℕ) :
    ∃ n : ℕ, B < (n:ℝ) ∧ 0 < n ∧ durationChain n L a C := by
  let M := 2*((L:ℝ)+2)
  let b := (1+a)/2
  let ε := (1-a)/80
  have hb : 0 < 1-b := by unfold b; linarith
  have he : 0 < ε := by unfold ε; linarith
  have hw := (window_spec (show 0 ≤ M by unfold M; positivity)).1
  obtain ⟨n,big⟩ := exists_nat_gt (max (max (max B ((L:ℝ)+1)) (b*((L:ℝ)+1)/(1-b)))
    (max (Real.exp (16*C)*4*M^2*C/ε) (C/window M)))
  have left := (le_max_left _ _).trans_lt big
  have right := (le_max_right _ _).trans_lt big
  have lo := (le_max_left _ _).trans_lt left
  have top := (le_max_left _ _).trans_lt lo
  have wide := (le_max_right _ _).trans_lt lo
  have pos : 1 < (n:ℝ) := (le_add_of_nonneg_left (Nat.cast_nonneg L)).trans_lt wide
  have hn : 0 < n := by exact_mod_cast (zero_lt_one.trans pos)
  refine ⟨n,top,hn,triad_duration_at ha ha' hc hn wide.le ?_ ?_ ?_⟩
  · have low := (div_lt_iff₀ hb).mp ((le_max_right _ _).trans_lt left)
    unfold b at low
    linarith only [low]
  · have low := (div_lt_iff₀ he).mp ((le_max_left _ _).trans_lt right)
    rw [mul_comm (n:ℝ)] at low
    exact low.le
  have low := ((le_max_right _ _).trans_lt right).trans_le (le_self_pow₀ pos.le (by norm_num : 2 ≠ 0))
  rw [div_lt_iff₀ (by positivity : 0 < (n:ℝ)^2),mul_comm]
  exact (div_lt_iff₀ hw).mp low

end PeriodicFlow
