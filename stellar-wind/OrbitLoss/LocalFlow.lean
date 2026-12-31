import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.Deriv.Prod
import OrbitLoss.Quarter

/-!
# Existence on the initial quarter period

Use coordinates (y,2p) and first slow the angular speed away from the
physical region. The factor two lets one Picard ball cover the entire
time interval. The next step will prove that the modified speed agrees
with the true one along the resulting solution.
-/

noncomputable section
namespace OrbitLoss
open Set Real Metric

namespace Auxiliary

def speed (y : ℝ) := (max (1 - |y|) 0)^2

lemma speed_cont : Continuous speed := by unfold speed; fun_prop

lemma speed_bounds (y : ℝ) : speed y ∈ Icc 0 1 := by
  have h : max (1 - |y|) 0 ≤ 1 := max_le (by linarith [abs_nonneg y]) zero_le_one
  exact ⟨sq_nonneg _, (pow_le_pow_left₀ (le_max_right _ _) h 2).trans (by norm_num)⟩

lemma speed_lip (x y : ℝ) : |speed x - speed y| ≤ 2 * |x - y| := by
  let a := max (1 - |x|) 0
  let b := max (1 - |y|) 0
  have h₁ : |a - b| ≤ |x - y| := by
    have hh := abs_le.mp (abs_abs_sub_abs_le_abs_sub x y)
    unfold a b
    rw [abs_le]
    simp only [max_def]
    split_ifs <;> constructor <;> linarith [hh.1, hh.2, abs_nonneg (x-y)]
  have h₂ : |a + b| ≤ 2 := by
    have ha : a ∈ Icc 0 1 := ⟨le_max_right _ _,max_le (by linarith [abs_nonneg x]) zero_le_one⟩
    have hb : b ∈ Icc 0 1 := ⟨le_max_right _ _,max_le (by linarith [abs_nonneg y]) zero_le_one⟩
    exact abs_le.mpr ⟨by linarith [ha.1,hb.1],by linarith [ha.2,hb.2]⟩
  rw [show speed x - speed y = (a+b)*(a-b) by unfold speed a b; ring,abs_mul]
  exact mul_le_mul h₂ h₁ (abs_nonneg _) (by norm_num)

def rhs (q : ℝ → ℝ) (t : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (-speed z.1 * z.2 / 2, 2 * speed z.1 * (z.1 + q t))

lemma bounded {q : ℝ → ℝ} {t : ℝ} (hq : q t ∈ Icc 0 1) (z : ℝ × ℝ)
    (hz : z ∈ closedBall (0 : ℝ × ℝ) 10) : ‖rhs q t z‖ ≤ 5 := by
  have h := mem_closedBall_zero_iff.mp hz
  rw [Prod.norm_def,Real.norm_eq_abs, Real.norm_eq_abs] at h
  have hs : |speed z.1| ≤ 1 := by
    rw [abs_of_nonneg (speed_bounds z.1).1]
    exact (speed_bounds z.1).2
  rw [rhs,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff]
  constructor
  · rw [abs_div,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith [mul_le_mul hs (max_le_iff.mp h).2 (abs_nonneg z.2) (by norm_num)]
  · rcases le_total 1 |z.1| with hl|hl
    · have he : speed z.1 = 0 := by simp [speed,max_eq_right (sub_nonpos.mpr hl)]
      simp [he]
    · have ha : |z.1 + q t| ≤ 2 := by
        linarith [abs_add_le z.1 (q t),abs_of_nonneg hq.1,hq.2]
      rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
      linarith [mul_le_mul hs ha (abs_nonneg _) (by norm_num)]

lemma difference {a b c d D : ℝ} (ha : |a| ≤ 1) (hab : |a-b| ≤ 2*D)
    (hd : |d| ≤ 11) (hcd : |c-d| ≤ D) : |a*c - b*d| ≤ 23*D := by
  rw [show a*c - b*d = a*(c-d) + (a-b)*d by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul]
  have hD := (abs_nonneg _).trans hcd
  linarith [mul_le_mul ha hcd (abs_nonneg _) (by norm_num),
    mul_le_mul hab hd (abs_nonneg _) (by linarith)]

lemma regular {q : ℝ → ℝ} {t : ℝ} (hq : q t ∈ Icc 0 1) :
    LipschitzOnWith 46 (rhs q t) (closedBall (0 : ℝ × ℝ) 10) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro z _ u hu
  let D := dist z u
  have hz : |z.1-u.1| ≤ D ∧ |z.2-u.2| ≤ D := by
    simp [D,Prod.dist_eq,Real.dist_eq]
  have hh := mem_closedBall_zero_iff.mp hu
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff] at hh
  have hs : |speed z.1| ≤ 1 := by
    rw [abs_of_nonneg (speed_bounds z.1).1]
    exact (speed_bounds z.1).2
  have hv : |speed z.1 - speed u.1| ≤ 2*D := (speed_lip _ _).trans (by linarith [hz.1])
  have h₁ := difference hs hv (by linarith [hh.2] : |u.2| ≤ 11) hz.2
  have h₂ := difference hs hv
    (by linarith [hh.1,abs_add_le u.1 (q t),abs_of_nonneg hq.1,hq.2] : |u.1 + q t| ≤ 11)
    (show |z.1 + q t - (u.1 + q t)| ≤ D by simpa using hz.1)
  change dist (rhs q t z) (rhs q t u) ≤ _ * D
  rw [rhs, rhs, Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_le_iff]
  norm_num only [NNReal.coe_ofNat]
  have hD : 0 ≤ D := dist_nonneg
  constructor
  · rw [show -speed z.1 * z.2 / 2 - -speed u.1 * u.2 / 2 =
        -(speed z.1 * z.2 - speed u.1 * u.2) / 2 by ring,
      abs_div, abs_neg, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith
  · rw [show 2 * speed z.1 * (z.1 + q t) - 2 * speed u.1 * (u.1 + q t) =
       2 * (speed z.1 * (z.1 + q t) - speed u.1 * (u.1 + q t)) by ring,
      abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith

theorem solve {T : ℝ} {q : ℝ → ℝ} (ht : T ∈ Icc 0 (π/2))
    (hc : ContinuousOn q (Icc 0 T)) (hq : ∀ t ∈ Icc 0 T, q t ∈ Icc 0 1) :
    ∃ y p, Motion T (speed ∘ y) q y p := by
  let start : Icc 0 T := ⟨0,left_mem_Icc.mpr ht.1⟩
  have pic : IsPicardLindelof (rhs q) start 0 10 0 5 46 := {
    lipschitzOnWith := fun t h => regular (hq t h)
    continuousOn := by
      intro z _
      exact continuousOn_const.prodMk
        ((continuousOn_const.add hc).const_mul (2 * speed z.1))
    norm_le := by
      intro t h z hz
      norm_num
      exact bounded (hq t h) z hz
    mul_max_le := by
      norm_num [start,max_eq_left ht.1]
      linarith [ht.2,pi_lt_d2]
  }
  obtain ⟨Z,h₀,hd⟩ := pic.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  change Z 0 = 0 at h₀
  have cz : ContinuousOn Z (Icc 0 T) := fun t h => (hd t h).continuousWithinAt
  have de (t : ℝ) (h : t ∈ Ioo 0 T) : HasDerivAt Z (rhs q t (Z t)) t :=
    (hd t (Ioo_subset_Icc_self h)).hasDerivAt (Icc_mem_nhds h.1 h.2)
  refine ⟨fun t => (Z t).1,fun t => (Z t).2 / 2,cz.fst,cz.snd.div_const _,
    by simp [h₀],by simp [h₀],?_,?_⟩
  · intro t h
    have hh : HasDerivAt (fun s => (Z s).1) (rhs q t (Z t)).1 t :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (de t h)
    convert hh using 1
    dsimp [rhs]
    ring
  · intro t h
    have hh : HasDerivAt (fun s => (Z s).2) (rhs q t (Z t)).2 t :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (de t h)
    convert hh.div_const 2 using 1
    dsimp [rhs]
    ring

end Auxiliary
end OrbitLoss
