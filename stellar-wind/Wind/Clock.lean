import Wind.Comparison

/-! Swept angle distinguishes ordered radial histories. On this window
the angular clock is Lipschitz with respect to the forcing. -/

noncomputable section
namespace Wind
open Set Real OrbitLoss

variable {T F δ : ℝ} {q r p θ f R P φ : ℝ → ℝ}

lemma clock_order (n : Newton T θ q r p) (m : Newton T φ f R P)
    (ht : 0 ≤ T) (hle : ∀ t ∈ Icc 0 T, r t ≤ R t) :
    φ T ≤ θ T ∧ (θ T = φ T → r T = R T → EqOn r R (Icc 0 T)) := by
  have hd (t : ℝ) (h : t ∈ Ioo 0 T) : 0 ≤ (r t)⁻¹^2 - (R t)⁻¹^2 := by
    have hu := Ioo_subset_Icc_self h
    exact sub_nonneg.mpr (pow_le_pow_left₀ (inv_pos.mpr (m.positive t hu)).le
      (inv_anti₀ (n.positive t hu) (hle t hu)) _)
  have hm := rising (n.turn.cont.sub m.turn.cont)
    (fun t h => (n.turn.speed _ h).sub (m.turn.speed _ h)) hd
  refine ⟨?_,?_⟩
  · simpa [n.turn.start,m.turn.start] using hm (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht
  intro he hr
  have hθ : EqOn θ φ (Icc 0 T) := by
    intro t h
    have h₁ := hm (left_mem_Icc.mpr ht) h h.1
    have h₂ := hm h (right_mem_Icc.mpr ht) h.2
    simp only [Pi.sub_apply,n.turn.start,m.turn.start,he,sub_self] at h₁ h₂
    exact sub_eq_zero.mp (h₂.antisymm h₁)
  intro t h
  rcases h.1.eq_or_lt with hh|hl
  · rw [← hh,n.r0,m.r0]
  rcases h.2.eq_or_lt with hh|hu
  · rw [hh,hr]
  have hi : t ∈ Ioo 0 T := ⟨hl,hu⟩
  have hs := (n.turn.speed _ hi).unique ((m.turn.speed _ hi).congr_of_eventuallyEq
    (Filter.eventually_of_mem (Icc_mem_nhds hl hu) (fun _ hv => hθ hv)))
  have hb := le_of_sq_le_sq hs.le (inv_pos.mpr (m.positive _ h)).le
  exact (hle t h).antisymm ((inv_le_inv₀ (n.positive _ h) (m.positive _ h)).mp hb)

lemma clock_lip {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    |x⁻¹^2 - y⁻¹^2| ≤ 2*|x-y| := by
  have hp : 0 < x := by linarith
  have hq : 0 < y := by linarith
  have h₁ : |x⁻¹ - y⁻¹| ≤ |x-y| := by
    rw [show x⁻¹ - y⁻¹ = (y-x)/(x*y) by field_simp,abs_div,abs_of_pos (mul_pos hp hq),abs_sub_comm]
    exact div_le_self (abs_nonneg _) (one_le_mul_of_one_le_of_one_le hx hy)
  have h₂ : |x⁻¹+y⁻¹| ≤ 2 := by
    rw [abs_of_pos (add_pos (inv_pos.mpr hp) (inv_pos.mpr hq))]
    linarith [(inv_le_one₀ hp).mpr hx,(inv_le_one₀ hq).mpr hy]
  rw [sq_sub_sq,abs_mul]
  exact mul_le_mul h₂ h₁ (abs_nonneg _) (by norm_num)

lemma clock_upper (n : Newton T θ q r p) (m : Newton T φ f R P)
    (ht : 0 ≤ T) (hh : ∀ t ∈ Icc 0 T, |(r t)⁻¹^2 - (R t)⁻¹^2| ≤ δ) :
    θ T - φ T ≤ δ*T := by
  have hc : ContinuousOn (fun t => δ*t - (θ t - φ t)) (Icc 0 T) :=
    (continuousOn_const.mul continuousOn_id).sub (n.turn.cont.sub m.turn.cont)
  have hd (t : ℝ) (h : t ∈ Ioo 0 T) :
      HasDerivAt (fun s => δ*s - (θ s - φ s)) (δ-((r t)⁻¹^2-(R t)⁻¹^2)) t := by
    simpa using! ((hasDerivAt_id' t).const_mul δ).sub
      ((n.turn.speed _ h).sub (m.turn.speed _ h))
  have hm := rising hc hd
    (fun t h => sub_nonneg.mpr (abs_le.mp (hh t (Ioo_subset_Icc_self h))).2)
    (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht
  simpa [n.turn.start,m.turn.start] using hm

lemma clock_stability (n : Newton T θ q r p) (m : Newton T φ f R P)
    (ht : T ∈ Icc 0 (π/2)) (a : Track T F q r p) (b : Track T F f R P)
    (hδ : 0 ≤ δ) (hl : ∀ t ∈ Icc 0 T, |q t - f t| ≤ δ) :
    |θ T - φ T| ≤ 128*exp (132*T)*T*δ := by
  let L := 128*exp (132*T)*δ
  have hh (t : ℝ) (h : t ∈ Icc 0 T) : |(r t)⁻¹^2 - (R t)⁻¹^2| ≤ L := by
    have hw := in_window ht h
    have he := ((a.restrict h).stability (b.restrict h) hw hδ
      (fun s hs => hl s (Icc_subset_Icc_right h.2 hs)))
    have hr := (le_max_left _ _).trans he
    have hy := mul_le_mul_of_nonneg_right
      (exp_le_exp.mpr (show 132*t ≤ 132*T by linarith [h.2])) hδ
    exact (clock_lip ((a.restrict h).outside hw) ((b.restrict h).outside hw)).trans
      (by unfold L; linarith)
  have h₁ := clock_upper n m ht.1 hh
  have h₂ := clock_upper m n ht.1 (δ := L) (fun t h => by rw [abs_sub_comm]; exact hh t h)
  unfold L at h₁ h₂
  rw [abs_le]
  constructor <;> linarith

end Wind
