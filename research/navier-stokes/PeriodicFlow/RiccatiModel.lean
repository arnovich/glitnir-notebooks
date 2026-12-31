import PeriodicFlow.ExactOpen
import PeriodicFlow.RiccatiWindow

/-! The factorial forcing model uses the actual quadratic drift and the
linear shear growth. The order and the weight are independent inputs. -/
noncomputable section
namespace PeriodicFlow
open Real Set

def riccatiModel (C σ G a w : ℝ) (n : ℕ) : Prop :=
  riccatiControl (fun _ => C*a) (fun q => w * ((σ*a*q)^n / (n.factorial:ℝ))) G

private def modelForce (C σ a w : ℝ) (n : ℕ) (q : ℝ) : ℝ :=
  exp (C*a*(1-q)) * (w * ((σ*a*q)^n / (n.factorial:ℝ)))

variable {C σ G a w q : ℝ} {n : ℕ}

private theorem model_deriv (C a : ℝ) (q : ℝ) (_ : q ∈ Ico (0:ℝ) 1) :
    HasDerivWithinAt (fun q => C*a*(1-q)) (-(C*a)) (Ico 0 1) q :=
  (((hasDerivAt_id' q).const_sub 1).const_mul (C*a)).hasDerivWithinAt.congr_deriv
    (by ring)

private theorem model_force_eq (hσ : 0 < σ) (ha : 0 < a) (hw : 0 < w)
    (hq : 0 < q) (n : ℕ) :
    modelForce C σ a w n q = exp (sobolevScore C σ a (log w) q n) := by
  unfold modelForce
  apply log_injOn_pos (by simp only [mem_Ioi]; positivity) (by simp only [mem_Ioi]; positivity)
  rw [log_mul (by positivity) (by positivity), log_mul hw.ne' (by positivity),
    log_div (by positivity) (by positivity), log_pow, log_exp, log_exp, sobolevScore]
  ring

private theorem model_force_bound {B : ℝ} (hC : 0 < C) (hσ : 0 < σ) (ha : 0 < a)
    (hB : 0 < B) (hw : 0 < w)
    (small : C*a - n * log (C/σ) + log w + log B ≤ 0) :
    ∀ q : ℝ, 0 ≤ q → |modelForce C σ a w n q| ≤ 1 / B := by
  intro q hq
  have est (x : ℝ) (hx : 0 < x) : |modelForce C σ a w n x| ≤ 1 / B := by
    rw [model_force_eq hσ ha hw hx, abs_of_pos (exp_pos _), one_div, ← exp_log
      (show 0 < B by positivity), ← exp_neg, exp_le_exp]
    exact (sobolev_score_upper hC hσ ha (log w) n hx).trans (by linarith only [small])
  rcases hq.eq_or_lt with he | hp
  · subst q
    rcases n with _ | n
    · simp only [Nat.cast_zero,zero_mul,sub_zero] at small
      rw [show modelForce C σ a w 0 0 = exp (C*a + log w) by
        simp [modelForce, exp_add, exp_log hw], abs_of_pos (exp_pos _), one_div,
        ← exp_log (show 0 < B by positivity), ← exp_neg, exp_le_exp]
      linarith
    · simp [modelForce, hB.le]
  · exact est q hp

/-- Sufficient test by nonlinear existence in a ball of radius 1/(2G). -/
theorem riccati_control_small {D E H : ℝ → ℝ} (hC : 0 < C) (hσ : 0 < σ) (ha : 0 < a)
    (hG : 0 < G) (hw : 0 < w)
    (small : C*a - n * log (C/σ) + log w + log (4*G) ≤ 0)
    (hH : ∀ q ∈ Ico (0:ℝ) 1, HasDerivWithinAt H (-D q) (Ico 0 1) q)
    (hc : ContinuousOn H (Icc 0 1)) (he : ContinuousOn E (Icc 0 1))
    (hpos : ∀ q ∈ Icc (0:ℝ) 1, 0 ≤ H q)
    (upper : ∀ q ∈ Icc (0:ℝ) 1,
      exp (H q) * |E q| ≤ exp (C*a*(1-q)) * (w * ((σ*a*q)^n / (n.factorial:ℝ)))) :
    riccatiControl D E G := by
  rw [riccati_transform hH]
  have bound := model_force_bound hC hσ ha (by positivity) hw small
  refine riccati_path_small (G := G) (R := 1/(2*G)) (continuousOn_const.mul (Real.continuous_exp.comp_continuousOn hc.neg))
    ((Real.continuous_exp.comp_continuousOn hc).mul he) hG.le (by positivity) ?_ ?_
  · intro q hq
    rw [abs_of_pos (by positivity)]
    exact mul_le_of_le_one_right hG.le
      (exp_le_one_iff.mpr (neg_nonpos.mpr (hpos q hq)))
  · intro q hq
    rw [abs_mul,abs_of_pos (exp_pos _)]
    have cmp : exp (H q) * |E q| ≤ |modelForce C σ a w n q| :=
      (upper q hq).trans (le_abs_self _)
    apply (add_le_add_right (cmp.trans (bound q hq.1)) _).trans_eq
    field_simp
    ring

/-- A sufficient test that allows growth and forcing without endpoint limits. -/
theorem riccati_control_open {D E H : ℝ → ℝ} (hC : 0 < C) (hσ : 0 < σ) (ha : 0 < a)
    (hG : 0 < G) (hw : 0 < w)
    (small : C*a - n * log (C/σ) + log w + log (16*G) ≤ 0)
    (hH : ∀ q ∈ Ico (0:ℝ) 1, HasDerivWithinAt H (-D q) (Ico 0 1) q)
    (hc : ContinuousOn H (Ico 0 1)) (he : ContinuousOn E (Ico 0 1))
    (hpos : ∀ q ∈ Ico (0:ℝ) 1, 0 ≤ H q)
    (upper : ∀ q ∈ Ico (0:ℝ) 1,
      exp (H q) * |E q| ≤ exp (C*a*(1-q)) * (w * ((σ*a*q)^n / (n.factorial:ℝ)))) :
    riccatiControl D E G := by
  rw [riccati_transform hH]
  have bound := model_force_bound hC hσ ha (by positivity) hw small
  refine riccati_open_small hG (continuousOn_const.mul (Real.continuous_exp.comp_continuousOn hc.neg))
    ((Real.continuous_exp.comp_continuousOn hc).mul he) ?_ ?_
  · intro q hq
    rw [abs_of_pos (by positivity)]
    exact mul_le_of_le_one_right hG.le
      (exp_le_one_iff.mpr (neg_nonpos.mpr (hpos q hq)))
  · intro q hq
    rw [abs_mul,abs_of_pos (exp_pos _)]
    have cmp : exp (H q) * |E q| ≤ |modelForce C σ a w n q| :=
      (upper q hq).trans (le_abs_self _)
    exact cmp.trans (bound q hq.1)

theorem riccati_model_small (hC : 0 < C) (hσ : 0 < σ) (ha : 0 < a)
    (hG : 0 < G) (hw : 0 < w)
    (small : C*a - n * log (C/σ) + log w + log (4*G) ≤ 0) :
    riccatiModel C σ G a w n := by
  refine riccati_control_small hC hσ ha hG hw small (model_deriv C a)
    (by fun_prop) (by fun_prop)
    (fun q hq => mul_nonneg (mul_pos hC ha).le (sub_nonneg.mpr hq.2)) ?_
  intro q hq
  have := hq.1
  rw [abs_of_nonneg (by positivity : 0 ≤ w * ((σ*a*q)^n / (n.factorial:ℝ)))]

/-- A lower test on the forcing near its stationary point and on the
quadratic term in a later interval at distance 1/(Ca) from the endpoint. -/
theorem riccati_control_necessary {D E H : ℝ → ℝ} (hC : 0 < C) (hσ : 0 < σ) (ha : 0 < a)
    (hG : 0 < G) (hw : 0 < w) (hn : (n:ℝ) + 4 ≤ C*a)
    (hH : ∀ q ∈ Ico (0:ℝ) 1, HasDerivWithinAt H (-D q) (Ico 0 1) q)
    (hD : ∀ q ∈ Ico (0:ℝ) 1, C*a ≤ D q) (hE : ∀ q ∈ Ico (0:ℝ) 1, 0 ≤ E q)
    (lower : ∀ q ∈ Icc ((n+1:ℝ)/(C*a)) ((n+2:ℝ)/(C*a)),
      w * ((σ*a*q)^n / (n.factorial:ℝ)) ≤ E q)
    (sol : riccatiControl D E G) :
    C*a - n * log (C/σ) + log w + log G < 4 + 3 * log (C*a) := by
  let l := (n + 1 : ℝ)/(C*a)
  let r := (n + 2 : ℝ)/(C*a)
  let u := 1 - 2/(C*a)
  let v := 1 - 1/(C*a)
  let M := C*a - n*log (C/σ) + log w - (2 + log (C*a))
  have hp := mul_pos hC ha
  have hl : 0 < l := by unfold l; positivity
  have hr : r - l = 1/(C*a) := by unfold r l; ring
  have hv : v - u = 1/(C*a) := by unfold v u; ring
  have hru : r ≤ u := by
    unfold r u
    rw [le_sub_iff_add_le, ← add_div, div_le_iff₀ hp]
    linarith
  have hq : v < 1 := sub_lt_self _ (one_div_pos.mpr hp)
  have f (q : ℝ) (hq : q ∈ Icc l r) : exp M ≤ modelForce C σ a w n q := by
    rw [model_force_eq hσ ha hw (hl.trans_le hq.1), exp_le_exp]
    have hn' := log_le_log (by positivity : 0 < (n : ℝ)+1) (show (n:ℝ)+1 ≤ C*a by linarith)
    have hs : C*a - n * log (C/σ) + log w - (1 + log (n+1 : ℝ)) ≤
        sobolevScore C σ a (log w) l n := sobolev_score_lower hC hσ ha _ _
    have hm := log_le_log (mul_pos (mul_pos hσ ha) hl)
      (mul_le_mul_of_nonneg_left hq.1 (mul_pos hσ ha).le)
    have diff := mul_le_mul_of_nonneg_left (show q-l ≤ 1/(C*a) by linarith [hq.2]) hp.le
    rw [mul_div_cancel₀ _ hp.ne'] at diff
    unfold M sobolevScore
    unfold sobolevScore at hs
    linarith only [hs,hn',diff,mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg n)]
  have g (q : ℝ) (hq : q ∈ Icc u v) : exp (log G - 2) ≤ G * exp (-(C*a*(1-q))) := by
    rw [sub_eq_add_neg, exp_add, exp_log hG]
    apply mul_le_mul_of_nonneg_left _ hG.le
    rw [exp_le_exp,neg_le_neg_iff]
    have eq := mul_le_mul_of_nonneg_left (show 1-q ≤ 2/(C*a) by
      unfold u at hq; linarith [hq.1]) hp.le
    rwa [mul_div_cancel₀ _ hp.ne'] at eq
  let J := fun q => H q - H u + 2
  have dj (q : ℝ) (hq : q ∈ Ico (0:ℝ) 1) :
      HasDerivWithinAt J (-D q) (Ico 0 1) q := ((hH q hq).sub_const _).add_const _
  have anti : AntitoneOn (fun q => J q - C*a*(1-q)) (Ico 0 1) := by
    have dd (q : ℝ) (hq : q ∈ Ico (0:ℝ) 1) := (dj q hq).sub (model_deriv C a q hq)
    exact antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ico _ _)
      (fun q hq => (dd q hq).continuousWithinAt)
      (f' := fun q => -D q - -(C*a))
      (fun q hq => (dd q (interior_subset hq)).mono interior_subset)
      (fun q hq => sub_nonpos.mpr (neg_le_neg (hD q (interior_subset hq))))
  have hu : u ∈ Ico (0:ℝ) 1 := by constructor <;> linarith [one_div_pos.mpr hp]
  have zero : J u - C*a*(1-u) = 0 := by
    unfold J u
    rw [sub_self,zero_add,sub_sub_cancel,mul_div_cancel₀ _ hp.ne',sub_self]
  have early (q : ℝ) (hq : q ∈ Icc l r) : exp M ≤ exp (J q) * E q := by
    have hpos := hl.trans_le hq.1
    have hqu := hq.2.trans hru
    have cmp := anti (show q ∈ Ico (0:ℝ) 1 from ⟨hpos.le,hqu.trans_lt hu.2⟩) hu hqu
    simp only [zero] at cmp
    exact (f q hq).trans (mul_le_mul (exp_le_exp.mpr (sub_nonneg.mp cmp))
      (lower q hq) (by positivity) (exp_pos _).le)
  have late (q : ℝ) (hq' : q ∈ Icc u v) : exp (log G - 2) ≤ G * exp (-J q) := by
    have cmp := anti hu (show q ∈ Ico (0:ℝ) 1 from ⟨hu.1.trans hq'.1,hq'.2.trans_lt hq⟩) hq'.1
    simp only [zero] at cmp
    exact (g q hq').trans (mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (neg_le_neg (sub_nonpos.mp cmp))) hG.le)
  have lb := riccati_two_windows ((riccati_transform dj).mp sol) (fun _ _ => by positivity)
    (fun q hq => mul_nonneg (exp_pos _).le (hE q hq))
    hl.le (by linarith [one_div_pos.mpr hp]) hru (by linarith [one_div_pos.mpr hp]) hq
    (exp_pos _) (exp_pos _) early late
  rw [hr,hv,show 1/(C*a) = exp (-log (C*a)) by rw [exp_neg, exp_log hp, one_div],
    ← exp_add, ← exp_add, ← exp_add, exp_lt_one_iff] at lb
  unfold M at lb
  linarith only [lb]

theorem riccati_model_necessary (hC : 0 < C) (hσ : 0 < σ) (ha : 0 < a)
    (hG : 0 < G) (hw : 0 < w) (hn : (n:ℝ) + 4 ≤ C*a)
    (sol : riccatiModel C σ G a w n) :
    C*a - n * log (C/σ) + log w + log G < 4 + 3 * log (C*a) := by
  exact riccati_control_necessary hC hσ ha hG hw hn (model_deriv C a)
    (fun _ _ => le_rfl) (fun q hq => by have := hq.1; positivity) (fun _ _ => le_rfl) sol

end PeriodicFlow
