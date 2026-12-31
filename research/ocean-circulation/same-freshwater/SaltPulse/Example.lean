import SaltPulse.Pulses

/-!
# An exact pair

The high level lasts r = 2 atan(1/2), the low level 2r. The exact calculations
use arctangent addition with a positive denominator on each leg. No rounded
times or numerical integration enter the witnesses.
-/
noncomputable section
namespace SaltPulse.Example
open Set MeasureTheory

def r : ℝ := 2 * Real.arctan (1/2)

def highMiddle := sandwich (1/2) 1 (2*r) r

def highEdges := sandwich 1 (1/2) r (2*r)

def horizon : ℝ := 2*r + r

theorem r_pos : 0 < r := mul_pos (by norm_num) (Real.arctan_pos.mpr (by norm_num))

theorem horizon_pos : 0 < horizon := by unfold horizon; linarith [r_pos]

private theorem step {v x y a : ℝ} (hv : 0 < v) (hx : x ∈ Icc (-4:ℝ) 4)
    (hy : y ∈ Icc (-4:ℝ) 4) (hd : y/v * -(x/v) < 1)
    (ha : (y/v + -(x/v)) / (1 - y/v * -(x/v)) = a) :
    P v y - P v x = Real.arctan a / v := by
  rw [P_eq hv hy,P_eq hv hx,travel,travel,← sub_div,sub_eq_add_neg,← Real.arctan_neg,
    Real.arctan_add hd,ha]

private theorem double_angle : Real.arctan (4/3) = r := by
  rw [r,Real.two_mul_arctan (by norm_num) (by norm_num)]
  norm_num

theorem high_middle {x : ℝ → ℝ} (h : Solution horizon highMiddle x) :
    x (2*r/2) = -3/8 ∧ x (2*r/2 + r) = 23/36 ∧ x horizon = 32/13 := by
  apply endpoint (u:=1/2) (v:=1) (A:=2*r) (B:=r)
    (by norm_num) (by norm_num) (by linarith [r_pos]) r_pos.le h
  · rw [step (a:=1/2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    unfold r
    ring
  · rw [step (a:=4/3) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      double_angle,div_one]
  · rw [step (a:=1/2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    unfold r
    ring

theorem high_edges {x : ℝ → ℝ} (h : Solution horizon highEdges x) :
    x (r/2) = -1/3 ∧ x (r/2 + 2*r) = 3/17 ∧ x horizon = 23/31 := by
  unfold horizon at h ⊢
  rw [add_comm (2*r) r] at h ⊢
  apply endpoint (u:=1) (v:=1/2) (A:=r) (B:=2*r)
    (by norm_num) (by norm_num) r_pos.le (by linarith [r_pos]) h
  · rw [step (a:=1/2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    unfold r
    ring
  · rw [step (a:=4/3) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      double_angle]
    ring
  · rw [step (a:=1/2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    unfold r
    ring

theorem same_histogram (g : ℝ → ℝ) :
    IntervalIntegrable (g ∘ highMiddle) volume 0 horizon ∧
    IntervalIntegrable (g ∘ highEdges) volume 0 horizon ∧
    (∫ t in (0:ℝ)..horizon, g (highMiddle t)) =
      (∫ t in (0:ℝ)..horizon, g (highEdges t)) := by
  have hw : 0 ≤ 2*r := by linarith [r_pos]
  obtain ⟨A,hA⟩ := histogram (1/2) 1 hw r_pos.le g
  obtain ⟨B,hB⟩ := histogram 1 (1/2) r_pos.le hw g
  rw [add_comm r (2*r)] at B hB
  exact ⟨A,B,hA.trans ((add_comm _ _).trans hB.symm)⟩

theorem middle_input : Admissible (1/2) 1 (2*r) r highMiddle :=
  middle_admitted (by norm_num) (by norm_num) (by linarith [r_pos]) r_pos.le

theorem edges_input : Admissible (1/2) 1 (2*r) r highEdges :=
  edges_admitted (by norm_num) (by norm_num) (by linarith [r_pos]) r_pos.le

theorem pair :
    ∃ x y, Solution horizon highMiddle x ∧ Solution horizon highEdges y ∧
      x horizon = 32/13 ∧ y horizon = 23/31 := by
  obtain ⟨x,hx,_⟩ := well_posed horizon_pos.le middle_input.integrable
  obtain ⟨y,hy,_⟩ := well_posed horizon_pos.le edges_input.integrable
  exact ⟨x,y,hx,hy,(high_middle hx).2.2,(high_edges hy).2.2⟩

#print axioms pair
end SaltPulse.Example
