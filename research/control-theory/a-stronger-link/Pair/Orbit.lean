import Transfer

/-! # The auxiliary orbit for small equal budgets

R, D, C and E are midpoint coordinates. The two drives will be C−E
and C+E. The orbit preserves a sphere and is reversible about the
plane D=E=0. Only its finite-time behaviour will be used. -/
namespace Chain.Shoot
open Set
noncomputable section

abbrev Point := Fin 4 → ℝ

/-- Coordinates are R, D, C and E in this order. -/
def field (K : ℝ) (w : Point) : Point :=
  ![2*w 2*w 3, (w 2)^2+(w 3)^2, -(w 1*w 2)-(w 0+K)*w 3,
    -(w 1*w 3)+(K-w 0)*w 2]

def radius (w : Point) : ℝ :=
  (w 0)^2+(w 1)^2+(w 2)^2+(w 3)^2

def seed (r h v : ℝ) : Point := ![v,0,Real.sqrt (r^2+h^2-v^2),0]

def mirror (w : Point) : Point := ![w 0,-w 1,w 2,-w 3]

def Orbit (K T : ℝ) (w : ℝ → Point) : Prop :=
  ∀ t ∈ Icc (-T) T, HasDerivWithinAt w (field K (w t)) (Icc (-T) T) t

variable {K T r h v : ℝ} {w : ℝ → Point}

theorem seed_radius (hv : v ∈ Icc 0 r) (h : ℝ) : radius (seed r h v) = r^2+h^2 := by
  have hh : 0 ≤ r^2+h^2-v^2 := by nlinarith only [hv.1,hv.2,sq_nonneg h]
  simp [radius,seed,Real.sq_sqrt hh]

theorem seed_mirror (r h v : ℝ) : mirror (seed r h v) = seed r h v := by
  funext i
  fin_cases i <;> simp [mirror,seed]

theorem mirror_radius (z : Point) : radius (mirror z) = radius z := by
  simp [radius,mirror]

theorem reverse_time (T : ℝ) : MapsTo (fun t => -t) (Icc (-T) T) (Icc (-T) T) := by
  intro t hh
  exact ⟨neg_le_neg hh.2, neg_le.mp hh.1⟩

/-- Convenience for scalar inequalities on a closed window. -/
theorem increasing {a b : ℝ} {f d : ℝ → ℝ}
    (hd : ∀ t ∈ Icc a b, HasDerivWithinAt f (d t) (Icc a b) t)
    (hs : ∀ t ∈ Icc a b, 0 ≤ d t) : MonotoneOn f (Icc a b) :=
  monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
    (fun t ht => (hd t ht).continuousWithinAt)
    (f' := d) (fun t ht => (hd t (interior_subset ht)).mono interior_subset)
    (fun t ht => hs t (interior_subset ht))

theorem decreasing {a b : ℝ} {f d : ℝ → ℝ}
    (hd : ∀ t ∈ Icc a b, HasDerivWithinAt f (d t) (Icc a b) t)
    (hs : ∀ t ∈ Icc a b, d t ≤ 0) : AntitoneOn f (Icc a b) :=
  antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b)
    (fun t ht => (hd t ht).continuousWithinAt)
    (f' := d) (fun t ht => (hd t (interior_subset ht)).mono interior_subset)
    (fun t ht => hs t (interior_subset ht))

/-- Multiplication of the field by any scalar leaves the sphere invariant.
This will let us construct the entire family with a compactly supported field. -/
theorem fixed_radius {a b : ℝ} {u : ℝ → ℝ}
    (hw : ∀ t ∈ Icc a b, HasDerivWithinAt w (u t • field K (w t)) (Icc a b) t)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) : radius (w t) = radius (w s) := by
  have hd : ∀ x ∈ Icc a b, HasDerivWithinAt (fun x => radius (w x)) ((fun _ => 0) x)
      (Icc a b) x := by
    intro x hx
    have H := hasDerivWithinAt_pi.mp (hw x hx)
    refine (((((H 0).pow 2).add ((H 1).pow 2)).add ((H 2).pow 2)).add
      ((H 3).pow 2)).congr_deriv ?_
    simp [field]
    ring
  have h₁ := increasing (d := fun _ => 0) hd (fun _ _ => le_rfl)
  have h₂ := decreasing (d := fun _ => 0) hd (fun _ _ => le_rfl)
  rcases le_total s t with e | e
  · exact le_antisymm (h₂ hs ht e) (h₁ hs ht e)
  · exact le_antisymm (h₁ ht hs e) (h₂ ht hs e)

theorem Orbit.reflect (hw : Orbit K T w) :
    Orbit K T (fun t => mirror (w (-t))) := by
  intro t ht
  have hm := reverse_time T
  have h := (hw (-t) (hm ht)).scomp (h := fun x => -x) t
    (hasDerivAt_id' t).neg.hasDerivWithinAt hm
  have hd := hasDerivWithinAt_pi.mp h
  apply hasDerivWithinAt_pi.mpr
  intro i
  fin_cases i
  · exact (hd 0).congr_deriv (by simp [mirror,field])
  · exact (hd 1).neg.congr_deriv (by simp [mirror,field])
  · exact (hd 2).congr_deriv (by simp [mirror,field]; ring)
  · exact (hd 3).neg.congr_deriv (by simp [mirror,field])

end
end Chain.Shoot
