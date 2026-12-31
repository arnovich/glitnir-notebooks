import PeriodicFlow.LogPackLaw
import PeriodicFlow.SimilarityBridge
import PeriodicFlow.SimilarityBudget

/-! A physical Fourier enstrophy envelope gives matching logarithmic order
at a failure time. The comparison uses smooth prefixes only. -/
namespace PeriodicFlow
open Filter Set

/-- All partial enstrophies of smooth physical solutions on shorter
intervals obey a common upper bound. No value at T is required. -/
def PackProfile (Z : Spectrum) (T C : ℝ) : Prop :=
  ∀ R : ℝ, 0 < R → R < T → ∃ S > R, ∃ v p, LogSlab (field Z) S v p ∧
    ∀ t ∈ Icc (0:ℝ) R, ∀ N > 0, (T-t) *
      (∑ k ∈ (log_finite N).toFinset, frequency k ^ 2 * ‖coefficient (v t) k‖ ^ 2)^2 ≤ C

variable {Z : Spectrum} {T C : ℝ} {u f : ℕ → ℝ → Spectrum}
    (cuts : ∀ i, LogCut (2^i) T Z (u i) (f i)) (data : PhysicalData Z) (ht : 0 < T)
    (fail : ¬ LogRegular Z T) (hc : 0 ≤ C) (rate : PackProfile Z T C)
include cuts data ht fail hc rate

theorem pack_two_sided (rule : LogPackRule) (absorb : TriadAbsorbRule)
    {ε H : ℝ} (he : 0 < ε) (hh : 1 ≤ H) (fit : 1/H^4 < T) :
    ∀ᶠ n in atTop,
      Real.log H ≤ packStart (mass (velocity frequency Z)^2) +
        500 * (∫ t in (0:ℝ)..T, triadPrefix H (u n) H t) ∧
      (∫ t in (0:ℝ)..T, triadPrefix H (u n) H t) ≤
        500*(C+ε)*(Real.log T + 4*Real.log H) + 125*mass Z^4 := by
  have pos : 0 < H := zero_lt_one.trans_le hh
  have shorter : T - 1/H^4 < T := sub_lt_self _ (by positivity)
  obtain ⟨S,lt,v,p,slab,bound⟩ := rate _ (sub_pos.mpr fit) shorter
  obtain ⟨K,approx⟩ := slab.similarity_rate data (sub_pos.mpr fit) lt shorter.le hc he bound
  have large := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)
  filter_upwards [large.eventually_gt_atTop K,large.eventually (eventually_ge_atTop (2*H)),
    pack_observed_log cuts data ht fail rule absorb H pos] with n big hn lower
  exact ⟨lower,similarity_budget (cuts n) data hh hn fit.le (add_nonneg hc he.le)
    (approx _ big _ _ ((cuts n).shorten shorter.le))⟩

theorem pack_rate_floor (rule : LogPackRule) (absorb : TriadAbsorbRule) :
    1/1000000 ≤ C := by
  by_contra! small
  obtain ⟨c,more,low⟩ := exists_between small
  let A := packStart (mass (velocity frequency Z)^2) + 500*(500*c*Real.log T + 125*mass Z^4)
  have margin : 0 < 1-1000000*c := by linarith only [low]
  let r := A/(1-1000000*c)+1
  let H := max (max 1 (1/T+1)) (Real.exp r)
  have hh : 1 ≤ H := (le_max_left _ _).trans (le_max_left _ _)
  have big : 1/T < H := (lt_add_one _).trans_le ((le_max_right _ _).trans (le_max_left _ _))
  have pos : 0 < H := zero_lt_one.trans_le hh
  have fit : 1/H^4 < T := by
    rw [div_lt_iff₀ (by positivity : 0 < H^4),mul_comm]
    exact (div_lt_iff₀ ht).mp (big.trans_le (le_self_pow₀ hh (by norm_num)))
  obtain ⟨n,lower,upper⟩ := (pack_two_sided cuts data ht fail hc rate rule absorb
    (sub_pos.mpr more) hh fit).exists
  rw [add_sub_cancel] at upper
  have high := Real.log_le_log (Real.exp_pos r) (show Real.exp r ≤ H from le_max_right _ _)
  rw [Real.log_exp] at high
  have gap := (div_lt_iff₀ margin).mp (lt_of_lt_of_le (lt_add_one _) high)
  unfold A at gap
  linarith only [lower,upper,gap]

end PeriodicFlow
