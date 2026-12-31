import FullOrbit.BudgetTime

/-! The minimum cost of attaining a radius and the corresponding
integral of the cubic source along the steepest allowable climb. -/

noncomputable section
namespace FullOrbit.Budget
open Set Real

variable {a b k : ℝ}

def cost (r : ℝ) := r+1/r-2

def cubic (r : ℝ) := r^2/2+1/r-3/2

def coeff (r : ℝ) := r+1/(r+1)

lemma cost_strict : StrictMonoOn cost (Ici 1) := by
  intro a ha b hb h
  change 1 ≤ a at ha
  have ha' : 0 < a := by linarith
  have hb' : 0 < b := by linarith
  have hu : 0 < a*b-1 := by nlinarith
  unfold cost
  field_simp
  linarith only [mul_pos (sub_pos.mpr h) hu]

lemma cost_root {v : ℝ} (hv : 0 ≤ v) :
    ∃ b ∈ Icc 1 (2+v), cost b = v := by
  have h : 1 ≤ 2+v := by linarith
  have cc : ContinuousOn cost (Icc 1 (2+v)) := by
    unfold cost
    fun_prop (disch := intro t ht; linarith [ht.1])
  obtain ⟨b,hb,he⟩ := intermediate_value_Icc h cc
    (show v ∈ Icc (cost 1) (cost (2+v)) from
      ⟨by unfold cost; linarith,by unfold cost; linarith [show 0 ≤ 1/(2+v) by positivity]⟩)
  exact ⟨b,hb,he⟩

lemma cost_eq (ha : 1 ≤ a) : cubic a = (1+a/2)*cost a := by
  have hp : 0 < a := by linarith
  unfold cubic cost
  field_simp
  ring

lemma coeff_pos (ha : 1 ≤ a) : 0 < coeff a := by
  have hp : 0 < a := by linarith
  unfold coeff
  positivity

lemma coeff_le (ha : 1 ≤ a) (hb : a ≤ b) : coeff a ≤ coeff b := by
  have hp : 0 < a := by linarith
  have hq : 0 < b := by linarith
  unfold coeff
  field_simp
  linarith only [mul_nonneg (sub_nonneg.mpr hb) (show 0 ≤ a*b+a+b by positivity)]

lemma slack (ha : 1 ≤ a) (hb : a ≤ b) :
    0 ≤ coeff b * (a^2-1) - (a^3-1) := by
  have hp : 0 < a := by linarith
  have he : a^3-1 = coeff a * (a^2-1) := by
    unfold coeff
    field_simp
    ring
  rw [he,sub_nonneg]
  exact mul_le_mul_of_nonneg_right (coeff_le ha hb) (by nlinarith)

lemma support (ha : 1 ≤ a) (hb : 1 ≤ b) :
    cubic a + coeff a*(cost b-cost a) ≤ cubic b := by
  have hp : 0 < a := by linarith
  have hq : 0 < b := by linarith
  have he : cubic b - (cubic a + coeff a*(cost b-cost a)) =
      (b-a)^2 * (1/2 - 1/(b*(a+1))) := by
    unfold cubic coeff cost
    field_simp
    ring
  rw [← sub_nonneg,he]
  refine mul_nonneg (sq_nonneg _) (sub_nonneg.mpr ?_)
  exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)

end FullOrbit.Budget
