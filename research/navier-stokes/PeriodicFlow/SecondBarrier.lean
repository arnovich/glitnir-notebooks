import PeriodicFlow.LogObstruction

/-! Charge the integrated squared discrepancy to a rescaled logarithmic barrier. -/
namespace PeriodicFlow
open Set MeasureTheory

private theorem second_absorb {c q m M v Y J : ℝ} (hc : 0 < c)
    (hq : 0 ≤ q) (hm : 0 ≤ m) (hy : 0 ≤ Y) (hj : 0 ≤ J)
    (interp : v ^ 2 ≤ q * Y) (guard : (1+2*c) * (q + m + c*J) ≤ 1) :
    (1+2*c) * (M*v + v^2/2 + M^2*m/4 + c*v^2) ≤
      M^2 * ((1+2*c) * (q + m + c*J)) / (4 - 2*((1+2*c) * (q + m + c*J))) +
        (1+2*c)*Y := by
  let a := 1+2*c
  have ha : 0 < a := by unfold a; positivity
  have eq : (1+2*c) * (q + m + c*J) = a*q + a*(m+c*J) := by unfold a; ring
  rw [eq] at guard ⊢
  have scale : (a*v)^2 ≤ (a*q)*(a*Y) := by
    linarith only [mul_le_mul_of_nonneg_left interp (sq_nonneg a)]
  have bound := log_absorb (M := M) (mul_nonneg ha.le hq)
    (mul_nonneg ha.le (add_nonneg hm (mul_nonneg hc.le hj))) (mul_nonneg ha.le hy) scale guard
  have extra := mul_nonneg (sq_nonneg M) (mul_nonneg ha.le (mul_nonneg hc.le hj))
  unfold a at *
  linarith only [bound, extra]

/-- Every positive choice of c reserves c times the integrated squared discrepancy
in the barrier, at the cost of scaling the starting value by 1+2c. -/
theorem second_barrier {T x c : ℝ} {q m M v Y : ℝ → ℝ}
    (ht : 0 ≤ T) (hx : 0 < x) (hc : 0 < c) (small : (1+2*c)*x < 1)
    (cq : ContinuousOn q (Icc 0 T)) (cm : ContinuousOn m (Icc 0 T))
    (cM : ContinuousOn M (Icc 0 T)) (cv : ContinuousOn v (Icc 0 T))
    (cy : ContinuousOn Y (Icc 0 T))
    (nn : ∀ s ∈ Icc (0:ℝ) T, 0 ≤ q s ∧ 0 ≤ m s ∧ 0 ≤ Y s ∧ v s ^ 2 ≤ q s * Y s)
    (bal : ∀ t ∈ Icc (0:ℝ) T, q t + m t + (∫ s in (0:ℝ)..t, Y s) ≤
      x + ∫ s in (0:ℝ)..t, (M s * v s + v s ^ 2 / 2 + M s ^ 2 * m s / 4))
    (pass : (∫ s in (0:ℝ)..T, M s ^ 2) < 4 * Real.log (1/((1+2*c)*x)) - 2 + 2*((1+2*c)*x)) :
    (1+2*c)*c * (∫ s in (0:ℝ)..T, v s ^ 2) < 1 := by
  let a := 1+2*c
  let J := fun t => ∫ s in (0:ℝ)..t, v s ^ 2
  let Q := fun t => a * (q t + m t + c * J t)
  let F := fun s => M s * v s + v s ^ 2 / 2 + M s ^ 2 * m s / 4
  have ha : 0 < a := by unfold a; positivity
  have jn (s : ℝ) (hs : s ∈ Icc (0:ℝ) T) : 0 ≤ J s :=
    intervalIntegral.integral_nonneg hs.1 fun _ _ => sq_nonneg _
  have cj : ContinuousOn J (Icc 0 T) := by
    have prim := intervalIntegral.continuousOn_primitive_interval'
      ((cv.pow 2).intervalIntegrable_of_Icc ht (μ := volume)) left_mem_uIcc
    rw [uIcc_of_le ht] at prim
    exact prim
  have cQ : ContinuousOn Q (Icc 0 T) :=
    continuousOn_const.mul ((cq.add cm).add (continuousOn_const.mul cj))
  have cf : ContinuousOn F (Icc 0 T) :=
    ((cM.mul cv).add ((cv.pow 2).div_const 2)).add (((cM.pow 2).mul cm).div_const 4)
  have last := right_mem_Icc.mpr ht
  have cap : Q T < 1 := by
    refine log_barrier (K := fun s => M s ^ 2) ht (mul_pos ha hx) small cQ (cM.pow 2)
      ?_ ?_ ?_ pass T last
    · intro s hs
      obtain ⟨hq,hm,_⟩ := nn s hs
      exact ⟨mul_nonneg ha.le (add_nonneg (add_nonneg hq hm) (mul_nonneg hc.le (jn s hs))),
        sq_nonneg _⟩
    · apply mul_le_mul_of_nonneg_left _ ha.le
      simpa [J] using bal 0 (left_mem_Icc.mpr ht)
    intro t mem guard
    have sub := Icc_subset_Icc (le_refl (0:ℝ)) mem.2
    have den (s : ℝ) (hs : s ∈ Icc (0:ℝ) t) : 4 - 2*Q s ≠ 0 := by
      linarith only [guard s hs]
    have ib : IntervalIntegrable (fun s => M s ^ 2 * Q s / (4 - 2*Q s)) volume 0 t :=
      ((((cM.pow 2).mul cQ).mono sub).div
        (continuousOn_const.sub (continuousOn_const.mul (cQ.mono sub))) den).intervalIntegrable_of_Icc mem.1
    have iF := (cf.mono sub).intervalIntegrable_of_Icc (μ := volume) mem.1
    have iV := ((cv.pow 2).mono sub).intervalIntegrable_of_Icc (μ := volume) mem.1
    have iY := (cy.mono sub).intervalIntegrable_of_Icc (μ := volume) mem.1
    have cmp := intervalIntegral.integral_mono_on mem.1 ((iF.add (iV.const_mul c)).const_mul a)
      (ib.add (iY.const_mul a)) (by
        intro s hs
        obtain ⟨hq,hm,hy,interp⟩ := nn s (sub hs)
        exact second_absorb hc hq hm hy (jn s (sub hs)) interp (guard s hs))
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add iF (iV.const_mul c),
      intervalIntegral.integral_add ib (iY.const_mul a), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at cmp
    change a * (q t + m t + c * J t) ≤ _
    unfold J
    simp only [F, Pi.pow_apply] at cmp
    linarith only [cmp, mul_le_mul_of_nonneg_left (bal t mem) ha.le]
  obtain ⟨hq,hm,_⟩ := nn T last
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (add_nonneg hq hm)) ha.le).trans_lt cap

end PeriodicFlow
