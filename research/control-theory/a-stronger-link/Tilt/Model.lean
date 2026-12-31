import Pair

/-! # A tilted family of trials for the simple bound

Take d near zero. In centered coordinates (R,D,C,E) the feedback
equations for the two controls C−E and C+E are polynomial. The timed
experiment will use compact restrictions of a global solution.
The quantity `shell` is an exact weighted sum of squares. -/
namespace Chain.Tilt
open Set Metric
noncomputable section

abbrev Point := Fin 4 → ℝ
abbrev Path := ℝ → Point

def field (d : ℝ) (z : Point) : Point :=
  let R := z 0
  let D := z 1
  let C := z 2
  let E := z 3
  ![2*C*E, C^2+E^2, -(D-d)*C-(R+2)*E, -(D+d)*E+(2-R)*C]

def seed (e : ℝ) : Point := ![2,0,1,e]

def U (z : Point) : ℝ := z 0-z 1

def V (z : Point) : ℝ := z 0+z 1

def p (z : Point) : ℝ := z 2-z 3

def s (z : Point) : ℝ := z 2+z 3

def shell (d : ℝ) (z : Point) : ℝ :=
  (2+d)*(U z^2+p z^2)+(2-d)*(V z^2+s z^2)

def Small (d : ℝ) : Prop := |d| ≤ 1/100000

def seeds : Set ℝ := Icc (-1/100) (1/100)

def radius (z : Point) : ℝ := (z 0)^2+(z 1)^2+(z 2)^2+(z 3)^2

def penalty (z : Point) : ℝ := (z 0-2)^2+2*(z 3)^2

def marker (z : Point) : ℝ := z 1*(z 0-2)+z 2*z 3

def good : Set Point := {z | z 1 = 0 ∧ 5-1/10000 ≤ radius z ∧
  radius z ≤ 5+1/10000 ∧ penalty z ≤ 1/5000}

structure Orbit (d e : ℝ) (w : Path) : Prop where
  start : w 0 ∈ good
  score : marker (w 0) = e
  ode : ∀ t, HasDerivAt w (field d (w t)) t

variable {d e : ℝ} {w : Path}

theorem Small.neg (hd : Small d) : Small (-d) := by simpa [Small] using hd

theorem seeds_neg (he : e ∈ seeds) : -e ∈ seeds :=
  ⟨by linarith only [he.2],by linarith only [he.1]⟩

theorem seed_sq (he : e ∈ seeds) : e^2 ≤ 1/10000 := by
  nlinarith only [he.1,he.2]

theorem seed_good (he : e ∈ seeds) : seed e ∈ good := by
  refine ⟨rfl,?_,?_,?_⟩ <;> simp [seed,radius,penalty] <;> linarith only [seed_sq he,sq_nonneg e]

theorem shell_fixed {l r : ℝ} {u : ℝ → ℝ}
    (hw : ∀ t ∈ Icc l r, HasDerivWithinAt w (u t • field d (w t)) (Icc l r) t)
    {a b : ℝ} (ha : a ∈ Icc l r) (hb : b ∈ Icc l r) :
    shell d (w a) = shell d (w b) := by
  have hd : ∀ t ∈ Icc l r,
      HasDerivWithinAt (fun t => shell d (w t)) ((fun _ => 0) t) (Icc l r) t := by
    intro t ht
    have H := hasDerivWithinAt_pi.mp (hw t ht)
    refine ((((((H 0).sub (H 1)).pow 2).add (((H 2).sub (H 3)).pow 2)).const_mul (2+d)).add
      (((((H 0).add (H 1)).pow 2).add (((H 2).add (H 3)).pow 2)).const_mul (2-d))).congr_deriv ?_
    simp [field]
    ring
  have up := Shoot.increasing (d := fun _ => 0) hd (fun _ _ => le_rfl)
  have dn := Shoot.decreasing (d := fun _ => 0) hd (fun _ _ => le_rfl)
  rcases le_total a b with h | h
  · exact le_antisymm (up ha hb h) (dn ha hb h)
  · exact le_antisymm (dn hb ha h) (up hb ha h)

theorem shell_bound (hd : Small d) {x : Point} (he : x ∈ good) {z : Point}
    (hz : shell d z = shell d x) : z ∈ closedBall (0 : Point) 10 := by
  obtain ⟨hd₁,hd₂⟩ := abs_le.mp hd
  have hu : 0 ≤ U z^2+p z^2 := by positivity
  have hv : 0 ≤ V z^2+s z^2 := by positivity
  have hb : U z^2+p z^2+(V z^2+s z^2) ≤ 36 := by
    have hl := mul_nonneg (show 0 ≤ 2+d-1 by linarith) hu
    have hr := mul_nonneg (show 0 ≤ 2-d-1 by linarith) hv
    have h₀ : shell d x ≤ 36 := by
      have h₁ := mul_le_mul_of_nonneg_right (show 2+d ≤ 3 by linarith)
        (show 0 ≤ U x^2+p x^2 by positivity)
      have h₂ := mul_le_mul_of_nonneg_right (show 2-d ≤ 3 by linarith)
        (show 0 ≤ V x^2+s x^2 by positivity)
      refine (add_le_add h₁ h₂).trans ?_
      have h := he.2.2.1
      unfold radius at h
      unfold U V p s
      linarith only [h]
    unfold shell at hz h₀
    linarith only [hz,h₀,hl,hr]
  unfold U V p s at hb
  rw [mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg (by norm_num)]
  intro i
  have b : (z i)^2 ≤ (10:ℝ)^2 := by
    fin_cases i <;> linarith! only [hb,sq_nonneg (z 0),sq_nonneg (z 1),
      sq_nonneg (z 2),sq_nonneg (z 3)]
  rw [Real.norm_eq_abs]
  exact (sq_le_sq.mp b).trans_eq (abs_of_pos (by norm_num))

def mirror (z : Point) : Point := ![z 0,-z 1,z 2,-z 3]

def reverse (w : Path) : Path := fun t => mirror (w (-t))

theorem Orbit.reflect (h : Orbit d e w) : Orbit (-d) (-e) (reverse w) := by
  have hg : reverse w 0 ∈ good := by
    simpa [reverse,mirror,good,radius,penalty] using h.start
  have hm : marker (reverse w 0) = -e := by
    rw [← h.score]
    simp [reverse,mirror,marker]
    ring
  refine ⟨hg,hm,?_⟩
  intro t
  have H := hasDerivAt_pi.mp (h.ode (-t))
  have neg := (hasDerivAt_id' t).neg
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · exact ((H 0).comp t neg).congr_deriv (by simp [field,reverse,mirror])
  · exact ((H 1).comp t neg).neg.congr_deriv (by simp [field,reverse,mirror])
  · exact ((H 2).comp t neg).congr_deriv (by simp [field,reverse,mirror]; ring)
  · exact ((H 3).comp t neg).neg.congr_deriv (by simp [field,reverse,mirror]; ring)

end
end Chain.Tilt
