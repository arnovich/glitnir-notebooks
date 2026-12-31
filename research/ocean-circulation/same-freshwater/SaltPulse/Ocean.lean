import SaltPulse.Barrier
import SaltPulse.Model

/-!
# The full scalar box equation

The drift now retains the change of flow direction at x = 4. We prove that
every solution stays in a finite interval determined by the forcing bound.
Within this interval a globally Lipschitz extension is exact. This gives
existence and uniqueness among **all** solutions of the original equation.
-/
noncomputable section
namespace SaltPulse
open Set MeasureTheory
open scoped NNReal

/-- Full salt-advection drift including reverse transport. -/
def ocean (x : ℝ) : ℝ := 16 - (4+x)*|4-x|

/-- Excursion from the attracting forward-flow equilibrium. -/
abbrev Pulse (T : ℝ) (q x : ℝ → ℝ) := Evolution ocean (-1) T q x

/-- Original salinity equation, with time in the units of the excursion. -/
theorem ocean_field (x q : ℝ) :
    (ocean x + q)/64 = 1/4 + q/64 - salt x * |1 - salt x| := by
  rw [ocean,salt,show (1:ℝ)-(1/2+x/8)=(4-x)/8 by ring,abs_div,abs_of_pos (by norm_num : (0:ℝ)<8)]
  ring

theorem ocean_low {x : ℝ} (h : x ≤ 4) : ocean x = x^2 := by
  rw [ocean,abs_of_nonneg (sub_nonneg.mpr h)]
  ring

theorem ocean_high {x : ℝ} (h : 4 ≤ x) : ocean x = 32 - x^2 := by
  rw [ocean,abs_of_nonpos (sub_nonpos.mpr h)]
  ring

theorem ocean_cont : Continuous ocean := by unfold ocean; fun_prop

variable {M i T : ℝ} {q x : ℝ → ℝ}

def clip (M x : ℝ) : ℝ := min (max x (-1)) M

private theorem clip_mem (m : 8 ≤ M) (x : ℝ) : clip M x ∈ Icc (-1:ℝ) M :=
  ⟨le_min (le_max_right _ _) (by linarith),min_le_right _ _⟩

theorem clip_fix {x : ℝ} (h : x ∈ Icc (-1:ℝ) M) : clip M x = x :=
  by rw [clip,max_eq_left h.1,min_eq_left h.2]

private theorem clip_norm (m : 8 ≤ M) (x : ℝ) :
    |4 + clip M x| ≤ 4+M ∧ |4 - clip M x| ≤ 4+M := by
  obtain ⟨a,b⟩ := clip_mem m x
  constructor <;> apply abs_le.mpr <;> constructor <;> linarith

theorem regular (m : 8 ≤ M) :
    ∃ K L : ℝ≥0, LipschitzWith K (ocean ∘ clip M) ∧
      ∀ u, ‖(ocean ∘ clip M) u‖ ≤ (L:ℝ) := by
  have K : 0 ≤ 4+M := by linarith
  refine ⟨⟨2*(4+M),by positivity⟩,⟨16+(4+M)^2,by positivity⟩,?_,?_⟩
  · have c : LipschitzWith 1 (clip M) := (LipschitzWith.id.max_const (-1)).min_const M
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have d := c.dist_le_mul x y
    simp only [Real.dist_eq,NNReal.coe_one,one_mul] at d
    have e : abs (|4-clip M x| - |4-clip M y|) ≤ |x-y| := by
      apply (abs_abs_sub_abs_le_abs_sub _ _).trans
      rw [sub_sub_sub_cancel_left,abs_sub_comm]
      exact d
    rw [Real.dist_eq,Real.dist_eq,Function.comp_apply,Function.comp_apply,ocean,ocean,
      sub_sub_sub_cancel_left,abs_sub_comm]
    have id : (4+clip M x)*|4-clip M x| - (4+clip M y)*|4-clip M y| =
        (4+clip M x)*(|4-clip M x| - |4-clip M y|) +
        (clip M x-clip M y)*|4-clip M y| := by ring
    rw [id]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_abs]
    have p := mul_le_mul (clip_norm m x).1 e (abs_nonneg _) K
    have r := mul_le_mul d (clip_norm m y).2 (abs_nonneg _) (abs_nonneg _)
    change _ ≤ 2*(4+M)*|x-y|
    linarith only [p,r]
  · intro u
    rw [Function.comp_apply,Real.norm_eq_abs,ocean]
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_abs,abs_of_pos (by norm_num : (0:ℝ) < 16)]
    change _ ≤ 16+(4+M)^2
    rw [sq]
    exact add_le_add (le_refl _) (mul_le_mul (clip_norm m u).1 (clip_norm m u).2
      (abs_nonneg _) K)

private theorem corridor {F : ℝ → ℝ} (hT : 0 ≤ T) (hi : i ∈ Icc (-1:ℝ) M)
    (bounds : ∀ t ∈ Icc 0 T, q t ∈ Icc (-1:ℝ) (M^2-32))
    (low : ∀ y, y < -1 → 1 ≤ F y) (high : ∀ y, M < y → F y ≤ 32-M^2)
    (h : Evolution F i T q x) : ∀ t ∈ Icc 0 T, x t ∈ Icc (-1:ℝ) M := by
  have s : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,hT⟩
  have l := h.floor s (show -1 ≤ x 0 by rw [h.start]; exact hi.1)
    (fun t ht p => by linarith only [low _ p,(bounds t ht).1])
  have u := h.ceiling s (show x 0 ≤ M by rw [h.start]; exact hi.2)
    (fun t ht p => by linarith only [high _ p,(bounds t ht).2])
  exact fun t ht => ⟨l t ht,u t ht⟩

theorem ocean_bound (m : 8 ≤ M) (hT : 0 ≤ T) (hi : i ∈ Icc (-1:ℝ) M)
    (bounds : ∀ t ∈ Icc 0 T, q t ∈ Icc (-1:ℝ) (M^2-32))
    (h : Evolution ocean i T q x) : ∀ t ∈ Icc 0 T, x t ∈ Icc (-1:ℝ) M := by
  apply corridor hT hi bounds _ _ h
  · intro y p
    rw [ocean_low (by linarith : y ≤ 4)]
    nlinarith
  · intro y p
    rw [ocean_high (by linarith : 4 ≤ y)]
    nlinarith

theorem ocean_well_posed (m : 8 ≤ M) (hT : 0 ≤ T) (hi : i ∈ Icc (-1:ℝ) M)
    (hq : IntervalIntegrable q volume 0 T)
    (bounds : ∀ t ∈ Icc 0 T, q t ∈ Icc (-1:ℝ) (M^2-32)) :
    ∃ x, Evolution ocean i T q x ∧ ∀ y, Evolution ocean i T q y → EqOn x y (Icc 0 T) := by
  obtain ⟨K,L,lip,cap⟩ := regular m
  obtain ⟨u,hu,uniq⟩ := solve i lip cap hT hq
  have P := corridor hT hi bounds (F:=ocean ∘ clip M)
    (by
      intro y p
      rw [Function.comp_apply,clip,max_eq_right p.le,min_eq_left (by linarith : -1 ≤ M),
        ocean_low (by norm_num : (-1:ℝ) ≤ 4)]
      norm_num)
    (by
      intro y p
      rw [Function.comp_apply,clip,min_eq_right (p.le.trans (le_max_left _ _)),
        ocean_high (by linarith : 4 ≤ M)])
    hu
  refine ⟨u,hu.replace (fun t ht => by rw [Function.comp_apply,clip_fix (P t ht)]),?_⟩
  intro y hy
  have H := ocean_bound m hT hi bounds hy
  exact uniq y (hy.replace (fun t ht => by rw [Function.comp_apply,clip_fix (H t ht)]))

#print axioms ocean_well_posed
end SaltPulse
