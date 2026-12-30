import PeriodicFlow.DrivenPath
import PeriodicFlow.NeighbourSign
import PeriodicFlow.TriadDirection
import PeriodicFlow.TriadDurationMode
import PeriodicFlow.TriadDurationPair

/-! Prescribed-time persistence for a finite collection of strict
forward comparisons. The initial amplitude may depend on the target
time, largest frequency and margin. -/
namespace PeriodicFlow
open Set

private theorem scale_window {V : Spectrum} {M : ℝ} (hm : 0 < M)
    (data : PhysicalData V) (size : mass V ≤ M) :
    ∃ v p, LogSlab (field V) (window M) v p := by
  have inv := inverse_data (w := V) (x := mass (inverseWeight V))
    ⟨data.rapid,data.real,data.div,data.mean,le_rfl⟩
  have recover : velocity frequency (inverseWeight V) = V := by
    funext i
    by_cases zero : i = 0
    · simp [zero,velocity,inverseWeight,data.mean]
    exact smul_inv_smul₀ (mt (ref_length_zero i).mp zero) _
  obtain ⟨hs,bound⟩ := window_spec hm.le
  have fit : Real.sqrt (window M) * (mass (velocity frequency (inverseWeight V)) + 1) ≤ 1/8 := by
    rw [recover]
    exact (mul_le_mul_of_nonneg_left (add_le_add_left size 1) (Real.sqrt_nonneg _)).trans bound
  obtain ⟨u,seg,start⟩ := launch (inverseWeight V) _ inv.rapid hs fit
  exact ⟨_,_,log_slab data hs seg start⟩

private theorem small_scale {K T ε M : ℝ} (Z : Spectrum)
    (hk : 0 < K) (ht : 0 < T) (he : 0 < ε) (hm : 0 < M) :
    ∃ α : ℝ, 0 < α ∧ mass (α • Z) ≤ M ∧
      Real.exp (K^2*T)*K*mass (α • Z)^2*T ≤ α*ε := by
  let A := Real.exp (K^2*T)*K*mass Z^2*T
  have hp := mass_nonneg Z
  have hn : 0 ≤ A := by unfold A; positivity
  let α := min (M/(mass Z+1)) (ε/(A+1))
  have pos : 0 < α := by unfold α; positivity
  have left : α*(mass Z+1) ≤ M :=
    (le_div_iff₀ (by positivity)).mp (min_le_left _ _)
  have right : α*(A+1) ≤ ε :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  refine ⟨α,pos,?_⟩
  rw [mass_scale Z pos.le]
  constructor
  · linarith only [left,pos]
  have ok : α*A ≤ ε := by linarith only [right,pos]
  unfold A at ok
  linarith only [mul_le_mul_of_nonneg_left ok pos.le]

/-- Every link remains near its forward optimum over the same physical time
interval, after a common positive rescaling of the original datum below any
prescribed positive mass budget M ≤ 1. -/
theorem triad_scale_duration_mass {Z : Spectrum} {q : ℕ → RefGrid} {K a b T M : ℝ} {L : ℕ}
    (data : PhysicalData Z) (ha : 0 ≤ a) (ab : a < b) (hb : b ≤ 1) (hk : 0 < K)
    (ht : 0 < T) (fit : T < window 1) (hm : 0 < M) (small : M ≤ 1)
    (links : ∀ j < L, let k := q (j+1); let l := q j
      frequency (k-l) = 1 ∧ 1 ≤ frequency l ∧ frequency l < frequency k ∧ frequency k ≤ K ∧
      ‖Z k‖ = 1 ∧ ‖Z (k-l)‖ = 1 ∧ ‖Z l‖ = 1 ∧
      0 < (signedWeight K k - signedWeight K l)*triExchange Z k l ∧
      b < triadEfficiency K Z k l) :
    ∃ α : ℝ, 0 < α ∧ PhysicalData (α • Z) ∧ mass (α • Z) ≤ M ∧
      ∃ v p, LogSlab (field (α • Z)) (window M) v p ∧
        ∀ t ∈ Icc (0:ℝ) T, ∀ j < L, durationSharp a K (q (j+1)) (q j) (coefficient (v t)) := by
  let ε := (b-a)/35
  have he : 0 < ε := by unfold ε; linarith
  obtain ⟨α,pos,size,drift⟩ := small_scale Z hk ht he hm
  have valid := neighbour_scaled_data data α
  obtain ⟨v,p,slab⟩ := scale_window hm valid size
  have hw : window 1 ≤ window M := by unfold window; gcongr
  refine ⟨α,pos,valid,size,v,p,slab,?_⟩
  intro t ts j hj
  let c := fun i => α⁻¹ * Real.exp (frequency i ^ 2 * t)
  have close (i : RefGrid) (keep : frequency i ≤ K) :
      ‖c i • coefficient (v t) i - Z i‖ ≤ ε := by
    have step := duration_mode valid slab (t := t) ⟨ts.1,ts.2.trans_lt (fit.trans_le hw)⟩ i
    have low := frequency_nonneg i
    have nn := ts.1
    have ti := ts.2
    have bound : Real.exp (frequency i ^ 2*t)*frequency i*mass (α • Z)^2*t ≤ α*ε := by
      exact le_trans (by gcongr) drift
    have eq : c i • coefficient (v t) i - Z i =
        α⁻¹ • (Real.exp (frequency i ^ 2 * t) • coefficient (v t) i - (α • Z) i) := by
      rw [smul_sub,Pi.smul_apply,inv_smul_smul₀ pos.ne',smul_smul]
    rw [eq,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ pos]
    exact step.trans bound
  obtain ⟨unit,lo,lt,top,nk,np,nl,forward,eff⟩ := links j hj
  have kp : frequency (q (j+1)-q j) ≤ K := unit.le.trans (lo.trans (lt.le.trans top))
  refine duration_rescale c (fun _ => by unfold c; positivity) ?_
  refine duration_pair (Z := Z) (b := b) ha (ab.le.trans hb) he.le
    (by unfold ε; linarith only [ha,hb]) (by unfold ε; linarith)
    unit lo lt top nk np nl ?_ (close _ top) (close _ kp) (close _ (lt.le.trans top))
  have lp : 0 < frequency (q j) := zero_lt_one.trans_le lo
  have up := lp.trans lt
  rw [triadEfficiency,abs_of_pos forward,triadDenominator,unit,nk,np,nl,one_mul,
    mul_one,mul_one,mul_one] at eff
  exact (lt_div_iff₀ (by positivity)).mp eff

/-- Specialization to the common unit-mass existence window. -/
theorem triad_scale_duration {Z : Spectrum} {q : ℕ → RefGrid} {K a b T : ℝ} {L : ℕ}
    (data : PhysicalData Z) (ha : 0 ≤ a) (ab : a < b) (hb : b ≤ 1) (hk : 0 < K)
    (ht : 0 < T) (fit : T < window 1)
    (links : ∀ j < L, let k := q (j+1); let l := q j
      frequency (k-l) = 1 ∧ 1 ≤ frequency l ∧ frequency l < frequency k ∧ frequency k ≤ K ∧
      ‖Z k‖ = 1 ∧ ‖Z (k-l)‖ = 1 ∧ ‖Z l‖ = 1 ∧
      0 < (signedWeight K k - signedWeight K l)*triExchange Z k l ∧
      b < triadEfficiency K Z k l) :
    ∃ α : ℝ, 0 < α ∧ PhysicalData (α • Z) ∧ mass (α • Z) ≤ 1 ∧
      ∃ v p, LogSlab (field (α • Z)) (window 1) v p ∧
        ∀ t ∈ Icc (0:ℝ) T, ∀ j < L, durationSharp a K (q (j+1)) (q j) (coefficient (v t)) :=
  triad_scale_duration_mass (q := q) data ha ab hb hk ht fit zero_lt_one le_rfl links

end PeriodicFlow
