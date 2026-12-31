import FullOrbit.BudgetCore

/-! Tangent inequalities for the physical clock. The tangent weight is
parametrized by its cube root so that the expressions are polynomials. -/

noncomputable section
namespace FullOrbit.Budget
open Set Real MeasureTheory

variable {L a p w : ℝ} {X Y : Arc L}

lemma elapsed (X : Arc L) (hp : p ∈ Icc 0 L) (ha : a ∈ Icc 0 p) :
    (∫ s in a..p, 1/(X.x s)^2) = X.t p - X.t a := by
  have sub := Icc_subset_Icc ha.1 hp.2
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ha.2 (X.ct.mono sub)
    (fun s hs => X.dt s ⟨ha.1.trans_lt hs.1,hs.2.trans_le hp.2⟩)
    ((continuousOn_const.div ((X.cx.mono sub).pow 2)
      (fun s hs => pow_ne_zero _ (X.pos s (sub hs)).ne')).intervalIntegrable_of_Icc ha.2)

private lemma tangent {x : ℝ} (hx : 0 < x) (hw : 0 ≤ w) :
    2*w^3*(1-x) ≤ 1/x^2 + (2*w^3-3*w^2) := by
  rw [← sub_le_iff_le_add,le_div_iff₀ (by positivity)]
  have he : 0 ≤ (w*x-1)^2*(1+2*w*x) := by positivity
  linarith only [he]

lemma tangent_area (X : Arc L) (hp : p ∈ Icc 0 L) (ha : a ∈ Icc 0 p) (hw : 0 ≤ w) :
    2*w^3*(∫ s in a..p, 1-X.x s) ≤ X.t p-X.t a+(p-a)*(2*w^3-3*w^2) := by
  have sub := Icc_subset_Icc ha.1 hp.2
  have h₁ : IntervalIntegrable (fun s => 1-X.x s) volume a p :=
    (continuousOn_const.sub (X.cx.mono sub)).intervalIntegrable_of_Icc ha.2
  have h₂ : IntervalIntegrable (fun s => 1/(X.x s)^2) volume a p :=
    (continuousOn_const.div ((X.cx.mono sub).pow 2)
      (fun s hs => pow_ne_zero _ (X.pos s (sub hs)).ne')).intervalIntegrable_of_Icc ha.2
  have h₃ : IntervalIntegrable (fun _ : ℝ => 2*w^3-3*w^2) volume a p := intervalIntegrable_const
  have hh := intervalIntegral.integral_mono_on ha.2 (h₁.const_mul (2*w^3)) (h₂.add h₃)
    (fun s hs => tangent (X.pos _ (sub hs)) hw)
  rwa [intervalIntegral.integral_const_mul,intervalIntegral.integral_add h₂ h₃,
    elapsed X hp ha,intervalIntegral.integral_const,smul_eq_mul] at hh

theorem time (hx : X.t L ≤ 2*π) (hp : p ∈ Icc 0 L) :
    (∫ s in (0:ℝ)..p, 1-X.x s) ≤ p*(1-√(p/(2*π))) := by
  rcases hp.1.eq_or_lt with h|h
  · rw [← h]
    simp
  let k := √(p/(2*π))
  have hk : 0 < k := by unfold k; positivity
  have h₂ : k^2*(2*π) = p := by
    rw [show k^2 = p / (2*π) from sq_sqrt (by positivity)]
    field_simp
  have ht := (X.strict.monotoneOn hp (right_mem_Icc.mpr X.ht) hp.2).trans hx
  have hw := tangent_area X hp (left_mem_Icc.mpr hp.1) (inv_pos.mpr hk).le
  rw [X.t0,sub_zero,sub_zero] at hw
  field_simp at hw
  change _ ≤ p*(1-k)
  have he : k^2*(2*π)*k = p*k := congrArg (fun v => v*k) h₂
  linarith only [hw,mul_le_mul_of_nonneg_right ht (pow_pos hk 3).le,he]

lemma mean_integral (X Y : Arc L) (hp : p ∈ Icc 0 L) :
    (∫ s in (0:ℝ)..p, 1-rho X Y s) =
      ((∫ s in (0:ℝ)..p, 1-X.x s)+(∫ s in (0:ℝ)..p, 1-Y.x s))/2 := by
  have ii (Z : Arc L) : IntervalIntegrable (fun s => 1-Z.x s) volume 0 p :=
    (continuousOn_const.sub (Z.cx.mono (Icc_subset_Icc_right hp.2))).intervalIntegrable_of_Icc hp.1
  rw [← intervalIntegral.integral_add (ii X) (ii Y),← intervalIntegral.integral_div]
  exact intervalIntegral.integral_congr (fun _ _ => by unfold rho; ring)

theorem mean_time (hx : X.t L ≤ 2*π) (hy : Y.t L ≤ 2*π) (hp : p ∈ Icc 0 L) :
    (∫ s in (0:ℝ)..p, 1-rho X Y s) ≤ p*(1-√(p/(2*π))) := by
  rw [mean_integral X Y hp]
  linarith [time hx hp,time hy hp]

lemma area_weight (hx : X.t L ≤ 2*π) (hp : p ∈ Icc 0 L) (ha : a ∈ Icc 0 p)
    (hw : 0 ≤ w) :
    2 * (w^3*(∫ s in (0:ℝ)..p, 1-X.x s) - (w^3-1)*(∫ s in (0:ℝ)..a, 1-X.x s)) ≤
      (2*π-p) + (p-a)*(1+2*w^3-3*w^2) := by
  have h₁ := tangent_area X (show a ∈ Icc 0 L from ⟨ha.1,ha.2.trans hp.2⟩)
    (left_mem_Icc.mpr ha.1) zero_le_one
  have h₂ := tangent_area X hp ha hw
  have ht := (X.strict.monotoneOn hp (right_mem_Icc.mpr X.ht) hp.2).trans hx
  have cc : ContinuousOn (fun s => 1-X.x s) (Icc 0 L) := continuousOn_const.sub X.cx
  have hh := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    ((cc.mono (Icc_subset_Icc_right (ha.2.trans hp.2))).intervalIntegrable_of_Icc ha.1)
    ((cc.mono (Icc_subset_Icc ha.1 hp.2)).intervalIntegrable_of_Icc ha.2)
  rw [← hh]
  linarith only [h₁,h₂,ht,X.t0]

end FullOrbit.Budget
