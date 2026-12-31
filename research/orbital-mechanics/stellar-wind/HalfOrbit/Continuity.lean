import HalfOrbit.Budget
import LongWind.Unique
import Wind.Clock

/-!
# Continuity of the terminal triple

For two winds within δ of one another, differentiate the squared distance
of the radial states plus δ² with an integrating factor. The angular rate
has Lipschitz constant two on the exterior region visited by either body.
-/

noncomputable section
namespace HalfOrbit
open Set Real OrbitLoss Wind

namespace Dependence

lemma acceleration {q f r R δ : ℝ} (hf : f ∈ Icc 0 1) (hr : 1 ≤ r) (hR : 1 ≤ R)
    (h : |q-f| ≤ δ) : |force q r - force f R| ≤ δ + 3*|r-R| := by
  have hh : |force q r - force f r| ≤ δ := by
    have hh : force q r - force f r = (q-f) / r^2 := by
      unfold force
      ring
    rw [hh,abs_div,abs_of_nonneg (sq_nonneg r)]
    exact (div_le_self (abs_nonneg _) (one_le_pow₀ hr)).trans h
  have he : |force f r - force f R| ≤ 3*|r-R| := by
    rw [abs_le]
    rcases le_total R r with hs|hs
    · obtain ⟨hl,hu⟩ := force_spread hf hR hs
      rw [abs_of_nonneg (sub_nonneg.mpr hs)]
      constructor <;> linarith
    · obtain ⟨hl,hu⟩ := force_spread hf hr hs
      rw [abs_of_nonpos (sub_nonpos.mpr hs)]
      constructor <;> linarith
  exact (abs_sub_le _ _ _).trans (add_le_add hh he)

lemma rate {x v a δ : ℝ} (h : |a| ≤ δ + 3*|x|) :
    0 ≤ 20 * (δ^2+x^2+v^2) - 2*x*v - 2*v*a := by
  have he : v*a ≤ |v| *(δ + 3*|x|) :=
    (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left h (abs_nonneg _))
  nlinarith only [he,sq_nonneg (x-v),sq_nonneg (|v|-δ),sq_nonneg (|v|-|x|),
    sq_abs v,sq_abs x,sq_nonneg x,sq_nonneg v,sq_nonneg δ]

variable {T δ : ℝ} {x v a : ℝ → ℝ}

lemma radial (cx : ContinuousOn x (Icc 0 T)) (cv : ContinuousOn v (Icc 0 T))
    (dx : ∀ t ∈ Ioo 0 T, HasDerivAt x (v t) t)
    (dv : ∀ t ∈ Ioo 0 T, HasDerivAt v (a t) t)
    (x₀ : x 0 = 0) (v₀ : v 0 = 0) (hδ : 0 ≤ δ)
    (ha : ∀ t ∈ Ioo 0 T, |a t| ≤ δ + 3*|x t|) {t : ℝ} (h : t ∈ Icc 0 T) :
    max |x t| |v t| ≤ exp (10*T)*δ := by
  let G := fun s => -exp (-20*s) * (δ^2 + x s ^ 2 + v s ^ 2)
  let g := fun s => exp (-20*s) *
    (20*(δ^2 + x s ^ 2 + v s ^ 2) - 2*x s*v s - 2*v s*a s)
  have hc : ContinuousOn G (Icc 0 T) :=
    (continuous_exp.comp (continuous_const.mul continuous_id)).neg.continuousOn.mul
      ((continuousOn_const.add (cx.pow 2)).add (cv.pow 2))
  have hd (s : ℝ) (hs : s ∈ Ioo 0 T) : HasDerivAt G (g s) s := by
    convert (((hasDerivAt_id' s).const_mul (-20)).exp.neg).mul
      ((((dx s hs).pow 2).const_add (δ^2)).add ((dv s hs).pow 2)) using 1
    norm_num [g]
    ring
  have hu := rising hc hd
    (fun s hs => mul_nonneg (exp_pos _).le (rate (v := v s) (ha s hs)))
    (left_mem_Icc.mpr (h.1.trans h.2)) h h.1
  have he : exp (-20*t) * (δ^2 + x t ^ 2 + v t ^ 2) ≤ δ^2 := by
    simpa [G,x₀,v₀] using hu
  rw [show -20*t = -(20*t) by ring,exp_neg,inv_mul_le_iff₀ (exp_pos _)] at he
  have hv : δ^2 + x t ^ 2 + v t ^ 2 ≤ (exp (10*T)*δ)^2 := by
    rw [mul_pow,pow_two (exp _),← exp_add]
    exact he.trans (mul_le_mul_of_nonneg_right
      (exp_le_exp.mpr (by linarith [h.2])) (sq_nonneg _))
  rw [max_le_iff]
  constructor <;> apply le_of_sq_le_sq _ (by positivity) <;> rw [sq_abs] <;>
    linarith [sq_nonneg (x t),sq_nonneg (v t),sq_nonneg δ]

end Dependence

/-- A common error bound on cumulative mass loss controls all three observed
coordinates. There is no upper bound on the length of the observation window. -/
theorem stability {T F δ : ℝ} {θ φ q f r R p P : ℝ → ℝ}
    (n : Newton T θ q r p) (m : Newton T φ f R P)
    (d : Capped T F id q) (e : Capped T F id f)
    (ht : 0 ≤ T) (hf : 0 < F) (hq : q T ≤ 1) (hu : f T ≤ 1)
    (hδ : 0 ≤ δ) (hl : ∀ t ∈ Icc 0 T, |q t - f t| ≤ δ) :
    max |θ T - φ T| (max |r T - R T| |p T - P T|) ≤ (1+2*T)*exp (10*T)*δ := by
  have D := LongWind.of_cap hf.le d hq
  have E := LongWind.of_cap hf.le e hu
  let L := exp (10*T)*δ
  have hL : 0 ≤ L := by unfold L; positivity
  have step (t : ℝ) (h : t ∈ Icc 0 T) : max |r t - R t| |p t - P t| ≤ L := by
    refine Dependence.radial (x := fun s => r s - R s) (v := fun s => p s - P s)
      (a := fun s => force (q s) (r s) - force (f s) (R s))
      (n.cr.sub m.cr) (n.cp.sub m.cp) (fun s hs => (n.dr s hs).sub (m.dr s hs))
      (fun s hs => (n.dp s hs).sub (m.dp s hs))
      (by simp [n.r0,m.r0]) (by simp [n.p0,m.p0]) hδ ?_ h
    intro s hs
    have hh := Ioo_subset_Icc_self hs
    exact Dependence.acceleration (E.bounds hh) (exterior n D hh) (exterior m E hh) (hl s hh)
  have limit (t : ℝ) (h : t ∈ Icc 0 T) : |(r t)⁻¹^2 - (R t)⁻¹^2| ≤ 2*L :=
    (clock_lip (exterior n D h) (exterior m E h)).trans
      (mul_le_mul_of_nonneg_left ((le_max_left _ _).trans (step t h)) (by norm_num))
  have h₁ := clock_upper n m ht limit
  have h₂ := clock_upper m n ht (δ := 2*L) (fun t h => by rw [abs_sub_comm]; exact limit t h)
  rw [show (1+2*T)*exp (10*T)*δ = L + 2*L*T by unfold L; ring]
  apply max_le
  · rw [abs_le]
    constructor <;> linarith
  exact (step T (right_mem_Icc.mpr ht)).trans (le_add_of_nonneg_right (by positivity))

end HalfOrbit
