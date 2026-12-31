import Pair.Gap

/-! # Passing from an ideal pulse to the prepared input

Only the initial distance to the source state and the terminal distance
to the desired amplitude need to be estimated. The bound is uniform
in the lengths and the shapes of the two pulses. -/
namespace Chain
noncomputable section

/-- Squared Euclidean distance of the amplitudes from the prepared source. -/
def defect (w : Amplitudes) (t : ℝ) : ℝ :=
  (1-w.x t)^2 + (w.a t)^2 + (w.b t)^2 + (w.y t)^2

variable {l r g K η A : ℝ} {w v : Amplitudes} {p s : ℝ → ℝ}

theorem reset_bound (hlr : l ≤ r) (hg : 0 < g) (hη : 0 < η)
    (hA : 0 ≤ A) (ha : A ≤ 1) (hw : Motion g K p s l r w)
    (left : defect w l ≤ η^2) (right : (A-w.y r)^2 ≤ η^2)
    (iv : Prepared v l) (hv : Motion g K p s l r v) :
    A^2 - 4*η ≤ (v.y r)^2 := by
  have H := hv.contracts hw hlr hg.le
  obtain ⟨hx,ha',hb,hy⟩ := iv
  have hbase : population (difference v w) l = defect w l := by
    simp [population,difference,defect,hx,ha',hb,hy]
  rw [hbase] at H
  have err : (w.y r-v.y r)^2 ≤ η^2 := by
    unfold population difference at H
    simp only [Pi.sub_apply] at H
    linarith only [H,left,sq_nonneg (v.x r-w.x r),sq_nonneg (v.a r-w.a r),
      sq_nonneg (v.b r-w.b r)]
  have lo : A-w.y r ≤ η := by nlinarith only [right,hη]
  have hi : w.y r-v.y r ≤ η := by nlinarith only [err,hη]
  linear_combination 2*A * lo + 2*A * hi + 4*η * ha + sq_nonneg (A-v.y r)

end
end Chain
