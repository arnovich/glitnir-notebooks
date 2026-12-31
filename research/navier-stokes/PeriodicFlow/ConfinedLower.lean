import PeriodicFlow.ConfinedResidual
import PeriodicFlow.RiccatiOrder

/-! Uniformly on subcritical linear orders the confined residual has
base one up to any prescribed subexponential loss. -/
noncomputable section
namespace PeriodicFlow
open Real Set Filter Topology

private theorem confined_log_loss {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) (K : ℝ) :
    ∀ᶠ a : ℝ in atTop, K + log a < ε * (C*a) := by
  have hl : Tendsto (fun x : ℝ => log x / x) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hi : Tendsto (fun x : ℝ => K / x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have ht := hi.add hl
  rw [zero_add] at ht
  filter_upwards [ht.eventually (gt_mem_nhds (mul_pos hε hC)), eventually_gt_atTop 0] with a he ha
  change K/a + log a/a < ε*C at he
  rw [← add_div,div_lt_iff₀ ha,mul_assoc] at he
  exact he

theorem confined_subcritical {C c ε : ℝ} (hC : 0 < C) (hL : 1 < log C)
    (hc : c < 1) (hε : 0 < ε) :
    ∀ᶠ a : ℝ in atTop, ∀ n : ℕ, (n:ℝ) ≤ c*(C/log C)*a →
      ∃ w, 0 < w ∧ -ε * (C*a) ≤ log w ∧
        ∀ q ∈ Icc ((n+1:ℝ)/(C*a)) ((n+2:ℝ)/(C*a)),
          ∃ t : ℝ, 0 ≤ t ∧ q = 1-exp (-t) ∧
          ∃ k ∈ Finset.Icc (-(n:ℤ)-1) ((n:ℤ)+1),
            exp (-2*t) * (w * ((a*q)^n / (n.factorial:ℝ))) ≤ |lastAction a n k t| := by
  let σ := exp (-ε/2)
  have hσ : 0 < σ := exp_pos _
  have lt : σ < 1 := exp_lt_one_iff.mpr (by linarith)
  let δ := (1-c)/2
  have hd : 0 < δ := half_pos (sub_pos.mpr hc)
  obtain ⟨K,hK,lo⟩ := confined_residual hσ lt (-log δ)
  filter_upwards [eventually_gt_atTop (2/(δ*C)), eventually_gt_atTop 0,
    confined_log_loss hC (half_pos hε) (-log K)] with a big ha small
  rw [div_lt_iff₀ (mul_pos hd hC)] at big
  intro n hn
  have hL₀ := zero_lt_one.trans hL
  have mul := mul_le_mul_of_nonneg_right hn hL₀.le
  rw [mul_right_comm, mul_assoc c,div_mul_cancel₀ _ hL₀.ne',mul_assoc] at mul
  have hn' := (le_mul_of_one_le_right (Nat.cast_nonneg n) hL.le).trans mul
  have hna := hn'.trans (mul_le_of_le_one_left (mul_pos hC ha).le hc.le)
  refine ⟨K/a * σ^n,by positivity,?_,?_⟩
  · rw [log_mul (by positivity) (by positivity),log_div hK.ne' ha.ne',log_pow]
    unfold σ
    rw [log_exp]
    linarith only [small,mul_le_mul_of_nonneg_left hna hε.le]
  intro q hq
  have hq₀ : 0 ≤ q := le_trans (by positivity) hq.1
  have bound := (le_div_iff₀ (mul_pos hC ha)).mp hq.2
  have hqδ : δ ≤ 1-q := by
    apply (mul_le_mul_iff_left₀ (mul_pos hC ha)).mp
    unfold δ at big ⊢
    linarith only [big,bound,hn']
  have pos := hd.trans_le hqδ
  let t := -log (1-q)
  have ht : 0 ≤ t := neg_nonneg.mpr (log_nonpos pos.le (sub_le_self _ hq₀))
  have hi : t ≤ -log δ := neg_le_neg (log_le_log hd hqδ)
  have eq : q = 1-exp (-t) := by unfold t; rw [neg_neg,exp_log pos,sub_sub_cancel]
  obtain ⟨k,hk,hk'⟩ := lo ha n ht hi
  refine ⟨t,ht,eq,k,hk,le_trans (le_of_eq ?_) hk'⟩
  rw [eq,show σ*a*(1-exp (-t)) = σ*(a*(1-exp (-t))) by ring,mul_pow σ]
  ring

end PeriodicFlow
