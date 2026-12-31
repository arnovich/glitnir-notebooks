import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import SAIF.DecayStart
import SAIF.Faces

/-! # Ordering two waiting times by the change in controller difference

The unloaded equations determine the evolution of their own reversed rates.
A quadratic inequality couples two of those rates so their largest mixed
terms cancel. A separate pair of bounds handles the fast controller pool.
Together they preserve a cone in which the controller difference decreases
strictly. Scalar comparisons then order the states at any two waiting times.
-/

namespace SAIF
open Set
noncomputable section

private def gain (p : State) : ℝ := alpha * kappa / (kappa + p 3)^2
private def damp (p : State) : ℝ := 0.03 + 8 * (p 2 + p 3)

private def dD (p : State) : ℝ := -0.46 * decayD p - decayV p

private def dV (p : State) : ℝ :=
  -0.0002 * decayD p - 0.77 * decayV p + decayU p + 0.4 * decayW p

private def dW (p : State) : ℝ :=
  (0.422944 + 0.01536 * damp p - 8 * p 3) * decayD p +
  (1.0216 - 0.048 * damp p) * decayV p -
  0.048 * decayU p - (damp p + 0.0192) * decayW p

private def dU (p : State) : ℝ :=
  (-0.12532 + 0.01536 * gain p) * decayD p +
  (0.278 - 0.048 * gain p) * decayV p -
  0.8 * decayU p - (0.32 + gain p) * decayW p - 0.4 * dW p

/-- Differentiate the four rate combinations in the zero-capacity phase. -/
private theorem rate_derivatives {t : ℝ} {S : Set ℝ} {X : ℝ → State}
    (h : HasDerivWithinAt X (field 0 (X t)) S t) (empty : X t 4 = 0)
    (pos : 0 < kappa + X t 3) :
    HasDerivWithinAt (fun s => decayD (X s)) (dD (X t)) S t ∧
    HasDerivWithinAt (fun s => decayV (X s)) (dV (X t)) S t ∧
    HasDerivWithinAt (fun s => decayU (X s)) (dU (X t)) S t ∧
    HasDerivWithinAt (fun s => decayW (X s)) (dW (X t)) S t := by
  have f := hasDerivWithinAt_pi.mp h
  have d : HasDerivWithinAt (fun s => decayD (X s)) (dD (X t)) S t := by
    refine (((f 1).add (((f 2).sub (f 3)).const_mul 0.03)).sub_const 2).congr_deriv ?_
    norm_num [field, flux, empty, dD, decayD, decayV]
    ring
  have y := (f 1).sub (f 0)
  have v : HasDerivWithinAt (fun s => decayV (X s)) (dV (X t)) S t := by
    refine (y.sub (d.const_mul 0.43)).congr_deriv ?_
    norm_num [field, flux, empty, dD, dV, decayD, decayV, decayU]
    ring
  have w : HasDerivWithinAt (fun s => decayW (X s)) (dW (X t)) S t := by
    have z := ((((f 2).const_mul 8).mul (f 3)).add ((f 3).const_mul 0.03)).sub (f 1)
    refine ((z.sub (y.const_mul 0.048)).add (d.const_mul 0.036)).congr_deriv ?_
    norm_num [field, flux, empty, dD, dW, decayD, decayV, decayU, decayW, damp]
    ring
  have c : HasDerivWithinAt (fun s => control (X s))
      (-(gain (X t) * field 0 (X t) 3)) S t := by
    refine ((hasDerivWithinAt_const t S (alpha * kappa)).fun_div
      ((f 3).const_add kappa) pos.ne').congr_deriv ?_
    unfold gain
    ring
  refine ⟨d, v, ?_, w⟩
  refine ((((f 0).sub c).sub (d.const_mul 0.232)).add (v.const_mul 0.2) |>.sub
    (w.const_mul 0.4)).congr_deriv ?_
  norm_num [field, dD, dV, dU, decayD, decayV, decayU, decayW]
  ring

private theorem sizes {p : State} (h : DecayCone p) :
    |decayV p| ≤ 0.08 * decayD p ∧ |decayU p| ≤ 0.027 * decayD p := by
  obtain ⟨pos, energy, _⟩ := h
  constructor
  · exact abs_le_of_sq_le_sq (by linarith [sq_nonneg (decayU p)]) (by positivity)
  · exact abs_le_of_sq_le_sq (by linarith [sq_nonneg (decayV p), sq_nonneg (decayD p)])
      (by positivity)

private theorem principal {p : State} (h : DecayCone p) :
    -0.54 * decayD p ≤ dD p := by
  unfold dD
  linarith [(abs_le.mp (sizes h).1).2]

private theorem product_limit {x y a b : ℝ} (hx : |x| ≤ a) (hy : |y| ≤ b) :
    -(a*b) ≤ x*y ∧ x*y ≤ a*b :=
  abs_le.mp ((abs_mul x y).trans_le
    (mul_le_mul hx hy (abs_nonneg y) ((abs_nonneg x).trans hx)))

private theorem gain_bound {p : State} (z : p 3 ∈ Icc (0.0942 : ℝ) 0.0946) :
    gain p ∈ Icc (7.958 : ℝ) 7.985 := by
  have lo : 0.241461 ≤ kappa + p 3 := by unfold kappa; linarith [z.1]
  have hi : kappa + p 3 ≤ 0.241861 := by unfold kappa; linarith [z.2]
  have pos : 0 < kappa + p 3 := by linarith
  constructor
  · apply (le_div_iff₀ (sq_pos_of_pos pos)).mpr
    have sq := pow_le_pow_left₀ pos.le hi 2
    norm_num [alpha, kappa] at sq ⊢
    linarith only [sq]
  · apply (div_le_iff₀ (sq_pos_of_pos pos)).mpr
    have sq := pow_le_pow_left₀ (by norm_num) lo 2
    norm_num [alpha, kappa] at sq ⊢
    linarith only [sq]

/-- The off-diagonal terms U and −V/9 cancel exactly in the derivative
of V² + 9U². These bounds retain the remaining coefficient errors. -/
private theorem errors {p : State}
    (d : p 2 - p 3 ∈ Icc (2.447 : ℝ) 2.458)
    (z : p 3 ∈ Icc (0.0942 : ℝ) 0.0946) (h : DecayCone p) :
    |dV p + 0.77 * decayV p - decayU p| ≤ 0.001 * decayD p ∧
    |dU p + 0.7808 * decayU p + decayV p / 9| ≤ 0.0025 * decayD p ∧
    |dW p + 21 * decayW p| ≤ 0.014 * decayD p := by
  have hD : |decayD p| ≤ decayD p := (abs_of_pos h.1).le
  obtain ⟨hV,hU⟩ := sizes h
  have hW := h.2.2
  have lower : 21.113 ≤ damp p := by unfold damp; linarith [d.1,z.1]
  have upper : damp p ≤ 21.208 := by unfold damp; linarith [d.2,z.2]
  have g := gain_bound z
  constructor
  · unfold dV
    exact abs_le.mpr ⟨by linarith [h.1,abs_le.mp hW], by linarith [h.1,abs_le.mp hW]⟩
  constructor
  · have a := product_limit (show |-0.12532 + 0.01536 * gain p -
        0.4 * (0.422944 + 0.01536 * damp p - 8 * p 3)| ≤ 0.0012 by
          apply abs_le.mpr
          constructor <;> linarith only [g.1,g.2,z.1,z.2,lower,upper]) hD
    have b := product_limit (show |0.278 - 0.048 * gain p + 1/9 -
        0.4 * (1.0216 - 0.048 * damp p)| ≤ 0.006 by
          apply abs_le.mpr
          constructor <;> linarith only [g.1,g.2,lower,upper]) hV
    have c := product_limit (show |-(0.32 + gain p) + 0.4 * (damp p + 0.0192)| ≤ 0.22 by
          apply abs_le.mpr
          constructor <;> linarith only [g.1,g.2,lower,upper]) hW
    unfold dU dW
    apply abs_le.mpr
    constructor <;> linarith only [a,b,c,h.1]
  · have a := product_limit (show |0.422944 + 0.01536 * damp p - 8 * p 3| ≤ 0.01 by
          apply abs_le.mpr
          constructor <;> linarith only [z.1,z.2,lower,upper]) hD
    have b := product_limit (show |1.0216 - 0.048 * damp p| ≤ 0.009 by
          apply abs_le.mpr
          constructor <;> linarith only [lower,upper]) hV
    have c := product_limit (show |21 - (damp p + 0.0192)| ≤ 0.23 by
          apply abs_le.mpr
          constructor <;> linarith only [lower,upper]) hW
    unfold dW
    apply abs_le.mpr
    constructor <;> linarith only [a,b,c,h.1,abs_le.mp hU]

private theorem curved_face {p : State} (h : DecayCone p)
    (v : |dV p + 0.77 * decayV p - decayU p| ≤ 0.001 * decayD p)
    (u : |dU p + 0.7808 * decayU p + decayV p / 9| ≤ 0.0025 * decayD p)
    (hit : (decayV p)^2 + 9 * (decayU p)^2 - (0.08 * decayD p)^2 = 0) :
    2 * decayV p * dV p + 18 * decayU p * dU p - 0.0128 * decayD p * dD p < 0 := by
  obtain ⟨a,b⟩ := sizes h
  have diagonal := mul_le_mul_of_nonneg_left (principal h) h.1.le
  linarith only [(product_limit a v).2, (product_limit b u).2, hit, diagonal,
    sq_nonneg (decayU p), sq_pos_of_pos h.1]

/-- The extra exponential face keeps the principal rate away from zero
on every finite interval, even when the trajectory slows almost to rest. -/
private def walls (m t : ℝ) (p : State) : Fin 4 → ℝ :=
  ![m - Real.exp (0.55 * (t - 14)) * decayD p,
    (decayV p)^2 + 9 * (decayU p)^2 - (0.08 * decayD p)^2,
    decayW p - 0.002 * decayD p, -decayW p - 0.002 * decayD p]

private def wallRates (t : ℝ) (p : State) : Fin 4 → ℝ :=
  ![-(Real.exp (0.55 * (t - 14)) * (0.55 * decayD p + dD p)),
    2 * decayV p * dV p + 18 * decayU p * dU p - 0.0128 * decayD p * dD p,
    dW p - 0.002 * dD p, -dW p - 0.002 * dD p]

private theorem wall_derivatives (m : ℝ) {t : ℝ} {S : Set ℝ} {X : ℝ → State}
    (h : HasDerivWithinAt X (field 0 (X t)) S t) (empty : X t 4 = 0)
    (pos : 0 < kappa + X t 3) (i : Fin 4) :
    HasDerivWithinAt (fun s => walls m s (X s) i) (wallRates t (X t) i) S t := by
  obtain ⟨d,v,u,w⟩ := rate_derivatives h empty pos
  fin_cases i
  · have weight := (((hasDerivWithinAt_id t S).sub_const 14).const_mul (0.55 : ℝ)).exp
    refine ((weight.mul d).const_sub m).congr_deriv ?_
    norm_num [wallRates, id]
    ring
  · refine (((v.pow 2).add ((u.pow 2).const_mul 9)).sub
        ((d.const_mul 0.08).pow 2)).congr_deriv ?_
    norm_num [wallRates]
    ring
  · exact w.sub (d.const_mul 0.002)
  · exact w.neg.sub (d.const_mul 0.002)

private theorem wall_start {p : State} (h : DecayCone p) (i : Fin 4) :
    walls (decayD p) 14 p i ≤ 0 := by
  fin_cases i
  · norm_num [walls]
  · exact sub_nonpos.mpr h.2.1
  · exact sub_nonpos.mpr (abs_le.mp h.2.2).2
  · exact sub_nonpos.mpr (neg_le.mp (abs_le.mp h.2.2).1)

private theorem wall_cone {m t : ℝ} {p : State} (hm : 0 < m)
    (h : ∀ i, walls m t p i ≤ 0) : DecayCone p := by
  have above : m ≤ Real.exp (0.55 * (t - 14)) * decayD p := sub_nonpos.mp (h 0)
  have lower : -decayW p ≤ 0.002 * decayD p := sub_nonpos.mp (h 3)
  exact ⟨pos_of_mul_pos_right (hm.trans_le above) (Real.exp_pos _).le,
    sub_nonpos.mp (h 1), abs_le.mpr ⟨by linarith, sub_nonpos.mp (h 2)⟩⟩

private theorem wall_inward {p : State} {m t : ℝ} (hm : 0 < m)
    (d : p 2 - p 3 ∈ Icc (2.447 : ℝ) 2.458)
    (z : p 3 ∈ Icc (0.0942 : ℝ) 0.0946)
    (h : ∀ i, walls m t p i ≤ 0) (i : Fin 4) (hit : walls m t p i = 0) :
    wallRates t p i < 0 := by
  have cone := wall_cone hm h
  obtain ⟨v,u,w⟩ := errors d z cone
  have pd := principal cone
  fin_cases i
  · exact neg_neg_of_pos (mul_pos (Real.exp_pos _) (show 0 < 0.55 * decayD p + dD p by
      linarith only [pd,cone.1]))
  · exact curved_face cone v u hit
  · change decayW p - 0.002 * decayD p = 0 at hit
    change dW p - 0.002 * dD p < 0
    linarith only [hit,pd,cone.1,(abs_le.mp w).2]
  · change -decayW p - 0.002 * decayD p = 0 at hit
    change -dW p - 0.002 * dD p < 0
    linarith only [hit,pd,cone.1,(abs_le.mp w).1]

/-- Every reversed velocity stays in the cone, and the principal rate
is bounded below by its initial value times exp(−0.55(t − 14)). -/
theorem decay_cone {τ : ℝ} {X : ℝ → State} (hs : solves 0 0 τ X)
    (box : ∀ t ∈ Icc 14 τ, X t 4 = 0 ∧ X t 2 - X t 3 ∈ Icc (2.447 : ℝ) 2.458 ∧
      X t 3 ∈ Icc (0.0942 : ℝ) 0.0946)
    (start : DecayCone (X 14)) :
    ∀ t ∈ Icc 14 τ, DecayCone (X t) ∧
      decayD (X 14) ≤ Real.exp (0.55 * (t - 14)) * decayD (X t) := by
  have sub : Icc (14 : ℝ) τ ⊆ Icc 0 τ := Icc_subset_Icc (by norm_num) le_rfl
  have keep := faces (a := 14) (b := τ) (f := fun t => walls (decayD (X 14)) t (X t))
    (d := fun t => wallRates t (X t))
    (by
      intro t ht
      obtain ⟨empty,_,z⟩ := box t ht
      exact wall_derivatives _ ((hs t (sub ht)).mono sub) empty
        (add_pos_of_pos_of_nonneg kappa_pos (by linarith [z.1])))
    (wall_start start)
    (by
      intro t ht
      obtain ⟨_,d,z⟩ := box t (Ico_subset_Icc_self ht)
      exact wall_inward start.1 d z)
  exact fun t ht => ⟨wall_cone start.1 (keep t ht), sub_nonpos.mp (keep t ht 0)⟩

private theorem velocity_bounds {p : State} (h : DecayCone p) (empty : p 4 = 0) :
    -field 0 p 1 ∈ Icc (0.35 * decayD p) (0.51 * decayD p) ∧
    -field 0 p 0 ∈ Icc (0.185 * decayD p) (0.28 * decayD p) ∧
    -field 0 p 3 ∈ Icc (-0.025 * decayD p) (-0.005 * decayD p) := by
  have v := abs_le.mp (sizes h).1
  have u := abs_le.mp (sizes h).2
  have w := abs_le.mp h.2.2
  unfold decayU at u
  unfold decayW at u w
  unfold decayV at u v
  norm_num [field,flux,empty,Set.mem_Icc]
  exact ⟨⟨by linarith only [v], by linarith only [v]⟩,
    ⟨by linarith only [u,v,w,h.1], by linarith only [u,v,w,h.1]⟩,
    ⟨by linarith only [v,w,h.1], by linarith only [v,w,h.1]⟩⟩

private theorem drops {a b : ℝ} {f g : ℝ → ℝ} (hab : a ≤ b)
    (diff : ∀ t ∈ Icc a b, HasDerivWithinAt f (g t) (Icc a b) t)
    (sign : ∀ t ∈ Icc a b, g t ≤ 0) : f b ≤ f a := by
  have anti : AntitoneOn f (Icc a b) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (f' := g) (convex_Icc a b)
      (fun t ht => (diff t ht).continuousWithinAt)
      (fun t ht => (diff t (interior_subset ht)).mono interior_subset)
      (fun t ht => sign t (interior_subset ht))
  exact anti (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab

/-- An inequality for the reversed rates transfers to finite differences
by applying scalar monotonicity to both linear combinations. -/
private theorem ratios {a b l u : ℝ} {f g d v : ℝ → ℝ} (hab : a ≤ b)
    (dd : ∀ t ∈ Icc a b, HasDerivWithinAt d (-v t) (Icc a b) t)
    (df : ∀ t ∈ Icc a b, HasDerivWithinAt f (g t) (Icc a b) t)
    (pos : 0 < d a - d b)
    (bounds : ∀ t ∈ Icc a b, -g t ∈ Icc (l * v t) (u * v t)) :
    (f a - f b) / (d a - d b) ∈ Icc l u := by
  have down := drops hab (f := fun t => f t - l * d t)
    (g := fun t => g t - l * -v t)
    (fun t ht => (df t ht).sub ((dd t ht).const_mul l))
    (fun t ht => by linarith only [(bounds t ht).1])
  have up := drops hab (f := fun t => u * d t - f t)
    (g := fun t => u * -v t - g t)
    (fun t ht => ((dd t ht).const_mul u).sub (df t ht))
    (fun t ht => by linarith only [(bounds t ht).2])
  exact ⟨(le_div_iff₀ pos).mpr (by linarith only [down]),
    (div_le_iff₀ pos).mpr (by linarith only [up])⟩

/-- The state differences between any two allowed waiting times have
controlled ratios to the strictly positive drop in controller difference. -/
theorem waiting_order {τ r s : ℝ} {X : ℝ → State} (hs : solves 0 0 τ X)
    (box : ∀ t ∈ Icc 14 τ, X t 4 = 0 ∧ X t 2 - X t 3 ∈ Icc (2.447 : ℝ) 2.458 ∧
      X t 3 ∈ Icc (0.0942 : ℝ) 0.0946)
    (start : DecayCone (X 14)) (hr : 14 ≤ r) (hrs : r < s) (ht : s ≤ τ) :
    WaitingOrder (X r) (X s) := by
  let d := fun t => X t 2 - X t 3
  let v := fun t => decayD (X t)
  have short : Icc r s ⊆ Icc (14 : ℝ) τ := Icc_subset_Icc hr ht
  have full : Icc r s ⊆ Icc (0 : ℝ) τ := Icc_subset_Icc (by linarith) ht
  have cone (t : ℝ) (h : t ∈ Icc r s) : DecayCone (X t) :=
    (decay_cone hs box start t (short h)).1
  have dx (i : Fin 5) (t : ℝ) (h : t ∈ Icc r s) :
      HasDerivWithinAt (fun u => X u i) (field 0 (X t) i) (Icc r s) t :=
    (hasDerivWithinAt_pi.mp (hs t (full h)) i).mono full
  have dd (t : ℝ) (h : t ∈ Icc r s) : HasDerivWithinAt d (-v t) (Icc r s) t := by
    refine ((dx 2 t h).sub (dx 3 t h)).congr_deriv ?_
    norm_num [field, v, decayD]
    ring
  have anti : StrictAntiOn d (Icc r s) :=
    strictAntiOn_of_hasDerivWithinAt_neg (f' := fun t => -v t) (convex_Icc r s)
      (fun t h => (dd t h).continuousWithinAt)
      (fun t h => (dd t (interior_subset h)).mono interior_subset)
      (fun t h => neg_lt_zero.mpr (cone t (interior_subset h)).1)
  have pos := sub_pos.mpr (anti (left_mem_Icc.mpr hrs.le) (right_mem_Icc.mpr hrs.le) hrs)
  have bounds := fun t h => velocity_bounds (cone t h) (box t (short h)).1
  exact ⟨pos, ratios hrs.le dd (dx 1) pos (fun t h => (bounds t h).1),
    ratios hrs.le dd (dx 0) pos (fun t h => (bounds t h).2.1),
    ratios hrs.le dd (dx 3) pos (fun t h => (bounds t h).2.2)⟩

end
end SAIF
