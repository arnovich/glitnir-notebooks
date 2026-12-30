import PeriodicFlow.RiccatiControl

/-! A necessary product inequality for two windows. A lower bound on
the forcing in the first window increases the state. In the later
window the reciprocal must decrease but remain positive. -/
noncomputable section
namespace PeriodicFlow
open Real Set

private theorem window_growth {x v : ℝ → ℝ} {a b k : ℝ} (hab : a < b)
    (dx : ∀ q ∈ Icc a b, HasDerivWithinAt x (v q) (Icc a b) q)
    (lb : ∀ q ∈ Icc a b, k ≤ v q) :
    k * (b-a) ≤ x b - x a := by
  obtain ⟨q,hq,eq⟩ := exists_hasDerivAt_eq_slope x v hab
    (fun q hq => (dx q hq).continuousWithinAt)
    (fun q hq => (dx q (Ioo_subset_Icc_self hq)).hasDerivAt (Icc_mem_nhds hq.1 hq.2))
  exact (le_div_iff₀ (sub_pos.mpr hab)).mp ((lb q (Ioo_subset_Icc_self hq)).trans_eq eq)

variable {f g : ℝ → ℝ} {a b c d F G : ℝ}

theorem riccati_two_windows (sol : riccatiPath g f)
    (hg : ∀ q ∈ Ico (0:ℝ) 1, 0 ≤ g q) (hf : ∀ q ∈ Ico (0:ℝ) 1, 0 ≤ f q)
    (ha : 0 ≤ a) (hab : a < b) (hbc : b ≤ c) (hcd : c < d) (hd : d < 1)
    (hF : 0 < F) (hG : 0 < G)
    (early : ∀ q ∈ Icc a b, F ≤ f q) (late : ∀ q ∈ Icc c d, G ≤ g q) :
    F * (b-a) * (G * (d-c)) < 1 := by
  obtain ⟨x,h₀,dx⟩ := sol
  have mono : MonotoneOn x (Ico 0 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ico _ _)
      (fun q hq => (dx q hq).continuousWithinAt)
      (f' := fun q => g q * x q^2 + f q)
      (fun q hq => (dx q (interior_subset hq)).mono interior_subset) ?_
    exact fun q hq => add_nonneg (mul_nonneg (hg q (interior_subset hq)) (sq_nonneg _))
      (hf q (interior_subset hq))
  have in₁ : Icc a b ⊆ Ico (0:ℝ) 1 :=
    fun q hq => ⟨ha.trans hq.1, hq.2.trans_lt (hbc.trans_lt (hcd.trans hd))⟩
  have in₂ : Icc c d ⊆ Ico (0:ℝ) 1 :=
    fun q hq => ⟨ha.trans (hab.le.trans (hbc.trans hq.1)), hq.2.trans_lt hd⟩
  have growth : F * (b-a) ≤ x b - x a := window_growth hab
    (v := fun q => g q * x q^2 + f q)
    (fun q hq => (dx q (in₁ hq)).mono in₁)
    (fun q hq => (early q hq).trans
      (le_add_of_nonneg_left (mul_nonneg (hg q (in₁ hq)) (sq_nonneg _))))
  have xa : 0 ≤ x a := h₀ ▸ mono (left_mem_Ico.mpr zero_lt_one)
    (in₁ (left_mem_Icc.mpr hab.le)) ha
  have xc : F * (b-a) ≤ x c := (growth.trans (sub_le_self _ xa)).trans
    (mono (in₁ (right_mem_Icc.mpr hab.le)) (in₂ (left_mem_Icc.mpr hcd.le)) hbc)
  have pc := (mul_pos hF (sub_pos.mpr hab)).trans_le xc
  have pos (q : ℝ) (hq : q ∈ Icc c d) : 0 < x q :=
    pc.trans_le (mono (in₂ (left_mem_Icc.mpr hcd.le)) (in₂ hq) hq.1)
  have recip : G * (d-c) ≤ -(x d)⁻¹ - -(x c)⁻¹ := by
    refine window_growth (x := fun q => -(x q)⁻¹)
      (v := fun q => -(-(g q * x q^2 + f q) / (x q)^2)) hcd
      (fun q hq => (((dx q (in₂ hq)).inv (pos q hq).ne').neg).mono in₂) ?_
    intro q hq
    rw [neg_div,neg_neg,le_div_iff₀ (sq_pos_of_pos (pos q hq))]
    exact (mul_le_mul_of_nonneg_right (late q hq) (sq_nonneg _)).trans
      (le_add_of_nonneg_right (hf q (in₂ hq)))
  have strict : G * (d-c) < 1 / x c := by
    rw [one_div]
    linarith only [recip,inv_pos.mpr (pos d (right_mem_Icc.mpr hcd.le))]
  have eq := (lt_div_iff₀ pc).mp strict
  rw [mul_comm] at eq
  exact (mul_le_mul_of_nonneg_right xc (mul_pos hG (sub_pos.mpr hcd)).le).trans_lt eq

end PeriodicFlow
