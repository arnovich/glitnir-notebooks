import Strip.Shoot
import Tilt.Sharp

/-! # Exact values at prescribed unequal budgets

The matching conditions below are checks on the physical parameters.
They do not require solving for an unknown trajectory. -/
namespace Chain.Strip
open Tilt
noncomputable section

def target (g B : ℝ) : ℝ := B/2*(g+B/2-2)
def side (g B : ℝ) : Prop := 9/5 ≤ B ∧ B ≤ 11/5 ∧
  2-1/50000 ≤ g+B/2 ∧ g+B/2 ≤ 2-1/100000

variable {g K P S d e B : ℝ} {w : Path}

theorem target_ok (h : side g B) : band (target g B) := by
  obtain ⟨hb,hB,h₁,h₂⟩ := h
  unfold band target
  constructor <;> nlinarith only [hb,hB,h₁,h₂]

private theorem unique_point {R D r h : ℝ}
    (hd : Tilt.Small d) (hr : 0 < r) (ht : r < 2) (hh : 9/10 ≤ h)
    (hR : 0 < R) (hD : 9/10 ≤ D)
    (radius : R^2 + D^2 - d*R*D = r^2 + h^2 - d*r*h)
    (eq : D*(R-2) = h*(r-2)) : D = h ∧ R = r := by
  have pos : 0 < D := by linarith only [hD]
  have pos' : 0 < D+h-2*d := by linarith only [hD,hh,(abs_le.mp hd).2]
  have H := sub_pos.mpr ht
  have c : 0 < D*(D+h-2*d)+(2-r)*(R+r) := by positivity
  have k : (D-h)*(D*(D+h-2*d)+(2-r)*(R+r)) = 0 := by
    linear_combination D*radius+(D*d-(R+r))*eq
  have y := sub_eq_zero.mp ((mul_eq_zero.mp k).resolve_right c.ne')
  rw [← y] at eq
  exact ⟨y,by linarith only [mul_left_cancel₀ pos.ne' eq]⟩

private theorem pin (q : Shot d e w) (hs : side g B)
    (h₁ : shell d (w 0) = (2+d)*g^2+(2-d)*(g+B)^2) (h₂ : mark w = target g B) :
    low w = g ∧ high w = g+B := by
  obtain ⟨hb,_,l,r⟩ := hs
  have hr : 0 < g+B/2 := by linarith only [l]
  have ht : g+B/2 < 2 := by linarith only [r]
  have hR : 0 < finalR w := by linarith only [q.r_bounds.1]
  have hh : 9/10 ≤ B/2 := by linarith only [hb]
  have H : (finalR w)^2+(finalD w)^2-d*finalR w*finalD w =
      (g+B/2)^2+(B/2)^2-d*(g+B/2)*(B/2) := by
    unfold finalR finalD
    linear_combination (1/4) * q.conserved + (1/4) * h₁
  obtain ⟨x,y⟩ := unique_point q.small hr ht hh hR q.d_bounds.1 H h₂
  unfold finalD at x
  unfold finalR at y
  constructor <;> linarith only [x,y]

theorem specified (hd : 0 < d) (hu : d ≤ 1/100000) (hk : 0 < K) (link : K^2 = 4-d^2)
    (rel : (2-d)*S*(S+2*g) = (2+d)*P*(P+2*g))
    (nearby : near (((2+d)*(g+P)^2+(2-d)*g^2)/4)) (hp : side g P) (hs : side g S) :
    ∃ e w, Fit g K P S d e w := by
  have small : Tilt.Small d := by unfold Tilt.Small; rwa [abs_of_pos hd]
  obtain ⟨e,w,q,sh,a,b⟩ := prescribe small nearby (target_ok hp) (target_ok hs)
  have f : shell d (w 0) = (2+d)*g^2+(2-d)*(g+S)^2 := by
    linear_combination sh-rel
  have r : shell (-d) (reverse w 0) = (2+ -d)*g^2+(2- -d)*(g+P)^2 := by
    have H : shell (-d) (reverse w 0) = shell d (w 0) := by
      simp [shell,reverse,Tilt.mirror,U,V,p,s]
      ring
    linear_combination H+sh
  obtain ⟨x,y⟩ := pin q hs f b
  obtain ⟨u,v⟩ := pin q.reflect hp r a
  exact ⟨e,w,⟨q,hd,hk,link,u,x,v,y⟩⟩

end
end Chain.Strip

namespace Chain

/-- A sufficient strip of prescribed unequal caps where the simple
population formula is exact. The units normalize the coupling to
√(4−d²). All tests are arithmetic. -/
theorem sharp_strip {g P S d : ℝ} (hd : 0 < d) (hu : d ≤ 1/100000)
    (rel : (2-d)*S*(S+2*g) = (2+d)*P*(P+2*g))
    (nearby : |((2+d)*(g+P)^2+(2-d)*g^2)/4-5| ≤ 9/100000)
    (hp : 9/5 ≤ P ∧ P ≤ 11/5 ∧ 2-1/50000 ≤ g+P/2 ∧ g+P/2 ≤ 2-1/100000)
    (hs : 9/5 ≤ S ∧ S ≤ 11/5 ∧ 2-1/50000 ≤ g+S/2 ∧ g+S/2 ≤ 2-1/100000) :
    IsLUB (joint g (Real.sqrt (4-d^2)) P S) (P*S/((P+2*g)*(S+2*g))) := by
  have H : 0 < 4-d^2 := by nlinarith only [hd,hu]
  obtain ⟨_,_,h⟩ := Strip.specified hd hu (Real.sqrt_pos.mpr H) (Real.sq_sqrt H.le)
    rel nearby hp hs
  exact h.exact_value

end Chain
