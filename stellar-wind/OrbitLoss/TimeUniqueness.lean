import OrbitLoss.TimeExistence

/-! Uniqueness compares the original radial accelerations on the region
r ≥ 1. No modification of the force law appears in this argument. -/

noncomputable section
namespace OrbitLoss
open Set Real

variable {T F : ℝ} {θ r q p φ R P : ℝ → ℝ}

private lemma force_lip {a b μ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hu : a⁻¹ ≤ 1) (hv : b⁻¹ ≤ 1) (hm : μ ∈ Icc 0 1) :
    |(1/a^3 - μ/a^2) - (1/b^3 - μ/b^2)| ≤ 5 * |a-b| := by
  let c := (a⁻¹)^2 + a⁻¹*b⁻¹ + (b⁻¹)^2 - μ*(a⁻¹+b⁻¹)
  have he : (1/a^3 - μ/a^2) - (1/b^3 - μ/b^2) = c * (a⁻¹-b⁻¹) := by
    unfold c
    simp only [div_eq_mul_inv,inv_pow]
    ring
  have ha' := (inv_pos.mpr ha).le
  have hb' := (inv_pos.mpr hb).le
  have hc : |c| ≤ 5 := by
    have h₁ := mul_le_mul hu hv hb' zero_le_one
    have h₂ := mul_le_mul hm.2 (add_le_add hu hv) (add_nonneg ha' hb') zero_le_one
    have h₃ := mul_nonneg hm.1 (add_nonneg ha' hb')
    unfold c
    rw [abs_le]
    constructor <;> nlinarith
  have hab : |a⁻¹-b⁻¹| ≤ |a-b| := by
    rw [show a⁻¹-b⁻¹ = -(a-b)*(a⁻¹*b⁻¹) by field_simp; ring, abs_mul,
      abs_neg, abs_of_nonneg (mul_nonneg ha' hb')]
    exact mul_le_of_le_one_right (abs_nonneg _) ((mul_le_mul hu hv hb' zero_le_one).trans (by norm_num))
  rw [he,abs_mul]
  exact mul_le_mul hc hab (abs_nonneg _) (by norm_num)

private lemma derivative_bound {a b c : ℝ} (hc : |c| ≤ 5 * |a|) :
    0 ≤ 6 * (a^2 + b^2) - (2 * a * b + 2 * b * c) := by
  have he := mul_le_mul_of_nonneg_left hc (abs_nonneg b)
  have hh : b*c ≤ 5 * |a| * |b| := by linarith [le_abs_self (b*c), abs_mul b c]
  have hs : 2 * |a| * |b| ≤ a^2 + b^2 := by
    nlinarith [sq_nonneg (|a| - |b|), sq_abs a,sq_abs b]
  nlinarith [sq_nonneg (a-b)]

theorem Newton.unique (a : Newton T θ q r p) (b : Newton T φ q R P)
    (ht : T ∈ Icc 0 (π/2)) (d : Capped T F id q) (hq : q T ≤ 1) :
    EqOn θ φ (Icc 0 T) ∧ EqOn r R (Icc 0 T) ∧ EqOn p P (Icc 0 T) := by
  have htπ : T < π := by linarith [ht.2,pi_pos]
  have ha := (a.angle_le d ht.1 htπ).trans htπ.le
  have hb := (b.angle_le d ht.1 htπ).trans htπ.le
  let G := fun t => -exp (-6*t) * ((r t - R t)^2 + (p t - P t)^2)
  have hc : ContinuousOn G (Icc 0 T) :=
    (continuous_exp.comp (continuous_const.mul continuous_id)).neg.continuousOn.mul
      (((a.cr.sub b.cr).pow 2).add ((a.cp.sub b.cp).pow 2))
  let D := fun t => exp (-6*t) * (6 * ((r t - R t)^2 + (p t - P t)^2) -
    (2 * (r t - R t) * (p t - P t) + 2 * (p t - P t) *
      ((1/(r t)^3 - (1-q t)/(r t)^2) - (1/(R t)^3 - (1-q t)/(R t)^2))))
  have hd (t : ℝ) (hs : t ∈ Ioo 0 T) : HasDerivAt G (D t) t := by
    convert (((hasDerivAt_id' t).const_mul (-6)).exp.neg).mul
      ((((a.dr t hs).sub (b.dr t hs)).pow 2).add (((a.dp t hs).sub (b.dp t hs)).pow 2)) using 1
    norm_num [D]
    ring
  have hr (t : ℝ) (hs : t ∈ Ioo 0 T) : 0 ≤ D t := by
    have h := Ioo_subset_Icc_self hs
    have hu := (a.restrict h.2).inverse_upper (d.restrict h.2) h.1 ((a.turn.range h).2.trans ha)
    have hv := (b.restrict h.2).inverse_upper (d.restrict h.2) h.1 ((b.turn.range h).2.trans hb)
    have hm : 1 - q t ∈ Icc (0:ℝ) 1 :=
      ⟨by linarith [(d.change h.1 h.2 le_rfl).1], by linarith [((d.restrict h.2).total (unit_sweep t) h.1).1]⟩
    exact mul_nonneg (exp_pos _).le
      (derivative_bound (force_lip (a.positive t h) (b.positive t h) hu hv hm))
  have eq (t : ℝ) (hs : t ∈ Icc 0 T) : r t = R t ∧ p t = P t := by
    have he := rising hc hd hr (left_mem_Icc.mpr ht.1) hs hs.1
    have h₀ : G 0 = 0 := by simp [G,a.r0,b.r0,a.p0,b.p0]
    rw [h₀] at he
    have hn : (r t - R t)^2 + (p t - P t)^2 ≤ 0 := by
      exact nonpos_of_mul_nonneg_right he (neg_neg_of_pos (exp_pos _))
    constructor <;> nlinarith [sq_nonneg (r t - R t),sq_nonneg (p t - P t)]
  refine ⟨?_,fun t h => (eq t h).1,fun t h => (eq t h).2⟩
  have dz (t : ℝ) (h : t ∈ Ioo 0 T) : HasDerivAt (fun s => θ s - φ s) 0 t := by
    have hh := (a.turn.speed t h).sub (b.turn.speed t h)
    simpa only [(eq t (Ioo_subset_Icc_self h)).1, sub_self] using! hh
  intro t h
  have hh := rising (g := fun _ => 0) (a.turn.cont.sub b.turn.cont) dz (fun _ _ => le_rfl)
    (left_mem_Icc.mpr ht.1) h h.1
  have hj := rising (g := fun _ => 0) (a.turn.cont.sub b.turn.cont).neg
    (fun s hs => by simpa only [neg_zero] using! (dz s hs).neg) (fun _ _ => le_rfl) (left_mem_Icc.mpr ht.1) h h.1
  simp [a.turn.start,b.turn.start] at hh hj
  linarith

end OrbitLoss
