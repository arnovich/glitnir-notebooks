module

public import Turnover.Supply
public import Bridge.Numerics

/-! A moving lower bound on PL limits the rate at which the whole
inventory can grow. A secant of the removal-corrected feedback then
gives a bound at every post-event time. -/
@[expose] public section
noncomputable section
namespace Bridge
open Turnover Set

def speed (k : ℝ) := (1.448-0.0006*k)*100/136
def line (k t : ℝ) := k - 27 + speed k * t
def driftPL (w : ℝ) := 4.4881 / (1 + w/1200) - 0.0005999*w
def budget (k : ℝ) := 300*(driftPL (line k 0) + driftPL (line k 600))

variable {k t : ℝ} {z : ℝ → State} {x : State}

theorem line_bounds (hk : k ∈ Icc (0 : ℝ) 2300) (ht : t ∈ Icc (0 : ℝ) 600) :
    -27 ≤ line k t ∧ line k t ≤ 2400 := by
  have hp : 0 ≤ speed k := by unfold speed; linarith only [hk.2]
  have hi := mul_le_mul_of_nonneg_left ht.2 hp
  have hl := mul_nonneg hp ht.1
  unfold line speed at *
  constructor <;> linarith only [hi,hl,hk.1,hk.2]

theorem line_floor (hz : Balance z (Icc 0 600)) (hd : Clamped z (Icc 0 600))
    (hk : k ∈ Icc (0 : ℝ) 2300) (hw : k ≤ (z 0).W) (ht : t ∈ Icc (0 : ℝ) 600) :
    line k t ≤ (z t).W := by
  have hx := hz.physical 0 (by norm_num)
  have hi : Start (z 0) 2441 (k - ((z 0).W - speed k * 0)) := by
    refine Start.of_pools hx ?_ ?_ ?_ <;> linarith only [hk.2, hw, State.P_nonneg _ hx]
  have hh := stages hz hd central (A := fun s => (z s).W - speed k * s)
    (q := fun s => (z s).removal + speed k) (k := k)
    (fun s hs => ((hz.dW s hs).fun_sub ((hasDerivWithinAt_id s _).const_mul
      (speed k))).congr_deriv (by ring)) hi
  have hs (s : ℝ) (h : s ∈ Icc (0 : ℝ) 600) : speed k * s ≤ speed k * 600 :=
    mul_le_mul_of_nonneg_left h.2 (by unfold speed; linarith only [hk.2])
  have hr := hh (fun s h hl => by
    have hu := hs s h
    have hn := (hz.physical s h).W
    unfold State.removal growth speed at *
    linarith only [hl, hu, hn])
    (fun s h hl _ => by
      have hu := hs s h
      unfold speed at hu hl
      exfalso
      linarith only [hu,hl,hk.2]) t ht
  unfold line
  linarith only [hr.2.2.2]

theorem drift_bound {w : ℝ} (h : x.Physical) (hl : -27 ≤ w) (hw : w ≤ x.W) :
    x.B - x.removal ≤ driftPL w := by
  have hb : x.B ≤ 4.4881/(1+w/1200) := by
    apply (State.B_upper h h.W le_rfl).trans
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by unfold ki; linarith only [h.W])
      (by linarith only [hl])]
    unfold eB kB ki
    linarith only [hw,h.W]
  unfold driftPL State.removal growth
  linarith only [hb,hw,h.W]

theorem drift_pos {w : ℝ} (hl : -27 ≤ w) (hu : w ≤ 2400) : 0 ≤ driftPL w := by
  unfold driftPL
  apply sub_nonneg.mpr
  rw [le_div_iff₀ (by linarith only [hl])]
  linarith only [mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ 1+w/1200 by linarith only [hl]),hu]

theorem chord (hk : k ∈ Icc (0 : ℝ) 2300) (ht : t ∈ Icc (0 : ℝ) 600) :
    driftPL (line k t) ≤ driftPL (line k 0) +
      (driftPL (line k 600) - driftPL (line k 0))*t/600 := by
  have hp (s : ℝ) (h : s ∈ Icc (0 : ℝ) 600) : 0 < 1200 + line k s := by
    linarith only [(line_bounds hk h).1]
  have h₀ := hp 0 (by norm_num)
  have h₁ := hp 600 (by norm_num)
  have h₂ := hp t ht
  have he : 4.4881 / (1 + line k t/1200) ≤ 4.4881 / (1 + line k 0/1200) +
      (4.4881 / (1 + line k 600/1200) - 4.4881 / (1 + line k 0/1200))*t/600 := by
    field_simp
    unfold line
    linarith only [mul_nonneg (sq_nonneg (speed k))
      (mul_nonneg ht.1 (sub_nonneg.mpr ht.2))]
  unfold driftPL line at *
  linarith only [he]

end Bridge
