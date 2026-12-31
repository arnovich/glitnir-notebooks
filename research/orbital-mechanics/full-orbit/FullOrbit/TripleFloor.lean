import FullOrbit.Budget
import FullOrbit.LambdaBridge
import FullOrbit.TripleGoals

/-! The two radius estimates used in the triple-zero estimates.
The denominator always stays positive, including at angular lag zero. -/

noncomputable section
namespace FullOrbit.Triple
open Real Set FilterGoals TripleGoals

variable {L d u r B a : ℝ} {X Y : Arc L}

/-- A split with a uniform bound on the angular area deficit. -/
structure Split (d r B : ℝ) : Prop where
  pos : 0 < r
  low : d*(1-√(d/(2*π))) ≤ B
  high : B ≤ 1
  threshold : B ≤ 17/10*r

def num (r B u : ℝ) := if u ≤ r then 1 else u-B*cut u
def den (d r u : ℝ) := if u ≤ r then gap d+158/100 else u
def radial (d r B u : ℝ) := num r B u / den d r u

lemma early (hd : 0 ≤ d) (hr : 0 < r) (ht : 94/100 ≤ 17/10*r) :
    Split d r (94/100) :=
  ⟨hr,by linarith only [Reflect.uniform_budget hd],by norm_num,ht⟩

lemma late (hp : d < 2*π) (ha : 3600/1000 ≤ a) (hd : a ≤ d) (hr : 0 < r)
    (hu : lateBound a ≤ 1) (ht : lateBound a ≤ 17/10*r) :
    Split d r (lateBound d) := by
  have monotone : lateBound d ≤ lateBound a := by
    have hh := mul_nonneg (sub_nonneg.mpr hd)
      (show 0 ≤ 1/2 - 59/1000*(gap d+gap a) by unfold gap; linarith)
    unfold lateBound gap at *
    linarith only [hh]
  refine ⟨hr,?_,monotone.trans hu,monotone.trans ht⟩
  unfold lateBound gap
  linarith only [Reflect.late_budget (show 3.6 ≤ d by linarith) hp.le]

lemma num_nn (hp : d < 2*π) (h : Split d r B) (hu : u ∈ Icc 0 d) :
    0 ≤ num r B u := by
  unfold num
  split_ifs with he
  · exact zero_le_one
  have hc : 0 ≤ cut u := by unfold cut; nlinarith [sq_nonneg u]
  have hi := hu.1
  rcases le_total u 1 with h₁|h₁
  · have hb : B ≤ 17/10*u := h.threshold.trans (by linarith)
    have hcut : cut u ≤ 56/100 := by
      unfold cut
      nlinarith [mul_nonneg hi (sub_nonneg.mpr h₁)]
    linarith only [mul_le_mul hb hcut hc (by positivity),hi]
  have hcut : cut u ≤ u := by
    have hl := hu.2.trans (Table.allowed hp)
    unfold cut
    linarith only [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr hl),h₁]
  linarith only [hcut,mul_le_mul_of_nonneg_right h.high hc]

lemma den_pos (hp : d < 2*π) (h : Split d r B) (u : ℝ) : 0 < den d r u := by
  unfold den
  split_ifs <;> linarith [h.pos,Table.gap_pos hp]

lemma radius (hm : AbsolutelyContinuousOnInterval (m X Y) 0 L)
    (hx : X.t L ≤ 2*π) (hy : Y.t L ≤ 2*π) (hd : d ∈ Icc 0 L)
    (hp : d < 2*π) (h : Split d r B) (hu : u ∈ Icc 0 d) :
    radial d r B u ≤ rho X Y (d-u) := by
  rw [radial,div_le_iff₀ (den_pos hp h u)]
  unfold num den
  split_ifs with he
  · have hs : d-u ∈ Icc 0 d := ⟨sub_nonneg.mpr hu.2,sub_le_self _ hu.1⟩
    have hr := Budget.rho_pos X Y (show d-u ∈ Icc 0 L from ⟨hs.1,hs.2.trans hd.2⟩)
    have hh := (div_le_iff₀ hr).mp (Budget.mean_radius hx hy hd hs)
    have hl := mul_le_mul_of_nonneg_left (show 2*π-d+π/2 ≤ gap d+158/100 by
      unfold gap; linarith [pi_lt_d4]) hr.le
    linarith only [hh,hl]
  rw [mul_comm (rho X Y _)]
  exact Budget.floor_of_area hm hd hp.le ⟨h.pos.trans (not_le.mp he),hu.2⟩
    ((Budget.mean_time hx hy hd).trans h.low)

end FullOrbit.Triple
