import PeriodicFlow.PicardPath

/-! Uniform-in-time convolution estimates in the sum of mode suprema. The two
input frequencies are reindexed by the output and the first input. -/

namespace PeriodicFlow
open Set

variable {G E : Type*} [AddCommGroup G] [DecidableEq G] [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {n : G → E} {T : ℝ}

set_option maxHeartbeats 600000 in
/-- Control each bilinear output by a single sequence independent of time. -/
theorem bilinear_envelope (a b : PicardPath G E T) (hn : ∀ k ≠ 0, ‖n k‖ = 1) :
    ∃ f : G → ℝ, (∀ k, 0 ≤ f k) ∧ HasSum f (‖a‖ * ‖b‖ / 2) ∧
      ∀ k, ∀ s ∈ Icc (0 : ℝ) T, ‖bilinear n (pathValue a s) (pathValue b s) k‖ ≤ f k := by
  let index := (Equiv.prodComm G G).trans ((Equiv.refl G).prodShear Equiv.subRight)
  let f : G × G → ℝ := fun z => ‖a z.1‖ * ‖b z.2‖
  let g : G × G → ℝ := fun z => f (index z) / 2
  have ha := path_norm_sum a
  have hb := path_norm_sum b
  have hf : Summable f := ha.summable.mul_of_nonneg hb.summable
    (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  have hg : Summable g := (index.summable_iff.mpr hf).div_const 2
  have hg0 : 0 ≤ g := fun _ => div_nonneg
    (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by norm_num)
  obtain ⟨fibers, outer⟩ := (summable_prod_of_nonneg hg0).mp hg
  refine ⟨fun k => ∑' p, g (k, p), fun _ => tsum_nonneg fun _ => hg0 _,
    outer.hasSum_iff.mpr ?_, ?_⟩
  · rw [← hg.tsum_prod, ← ha.tsum_eq, ← hb.tsum_eq,
      ha.summable.tsum_mul_tsum hb.summable hf]
    unfold g
    rw [tsum_div_const, index.tsum_eq f]
  intro k s hs
  have pairBound (p : G) :
      ‖weightedPair n (pathValue a s) (pathValue b s) k p‖ ≤ g (k, p) := by
    by_cases h : k = 0
    · rw [weightedPair, ite_eq_left h, norm_zero]
      exact hg0 _
    rw [weightedPair, ite_eq_right h]
    simp only [pathValue, hs, ↓reduceDIte]
    exact (leray_average (hn k h) _ _).trans
      (div_le_div_of_nonneg_right
        (mul_le_mul ((a p).norm_coe_le_norm _) ((b (k - p)).norm_coe_le_norm _)
          (norm_nonneg _) (norm_nonneg _)) (by norm_num))
  have hs' := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) pairBound (fibers k)
  exact (norm_tsum_le_tsum_norm hs').trans (hs'.tsum_le_tsum pairBound (fibers k))

/-- The factor 1/2 is retained when bounding differences in the path norm. -/
theorem flux_envelope_diff [CompleteSpace E] (a b : PicardPath G E T)
    (hn : ∀ k ≠ 0, ‖n k‖ = 1) :
    ∃ f : G → ℝ, (∀ k, 0 ≤ f k) ∧ HasSum f ((‖a‖ + ‖b‖) / 2 * ‖a - b‖) ∧
      ∀ k, ∀ s ∈ Icc (0 : ℝ) T,
        ‖flux n (pathValue a s) k - flux n (pathValue b s) k‖ ≤ f k := by
  obtain ⟨f, hf0, hf, leftBound⟩ := bilinear_envelope (a - b) a hn
  obtain ⟨g, hg0, hg, rightBound⟩ := bilinear_envelope b (a - b) hn
  refine ⟨fun k => f k + g k, fun k => add_nonneg (hf0 k) (hg0 k), ?_, ?_⟩
  · rw [show (‖a‖ + ‖b‖) / 2 * ‖a - b‖ = ‖a - b‖ * ‖a‖ / 2 + ‖b‖ * ‖a - b‖ / 2 by ring]
    exact hf.add hg
  intro k s hs
  let x := pathValue a s
  let y := pathValue b s
  have hx := (path_regular a).series s hs
  have hy := (path_regular b).series s hs
  have hd := ((path_regular a).sub (path_regular b)).series s hs
  have hx' := bilinear_add_left n (x - y) y x hn hd hy hx
  have hy' := bilinear_add_right n y (x - y) y hn hy hd hy
  rw [sub_add_cancel] at hx' hy'
  have eq : bilinear n x x - bilinear n y y =
      bilinear n (x - y) x + bilinear n y (x - y) := by
    rw [hx', hy', ← add_assoc, add_sub_cancel_right]
  have leftBound' := leftBound k s hs
  have rightBound' := rightBound k s hs
  rw [path_sub] at leftBound' rightBound'
  change ‖flux n x k - flux n y k‖ ≤ _
  rw [flux, flux, ← smul_sub, norm_smul, norm_neg, Complex.norm_I, one_mul,
    ← Pi.sub_apply, eq, Pi.add_apply]
  exact (norm_add_le _ _).trans (add_le_add leftBound' rightBound')

end PeriodicFlow
