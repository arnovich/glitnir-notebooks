import OrbitLoss.Model
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Where the eccentricity vector can point

For fixed angle α take a rotating projection of the two state coordinates.
Its derivative depends on the cumulative loss alone. In particular we can
compare nonsmooth loss histories without differentiating either of them.
-/

noncomputable section
namespace OrbitLoss
open Set Real

variable {T K : ℝ} {θ v q y p : ℝ → ℝ}

/-- Projection before the endpoint correction for cumulative loss. -/
def component (α : ℝ) (θ y p : ℝ → ℝ) (t : ℝ) :=
  y t * cos (θ t - α) + p t * sin (θ t - α)

lemma Motion.component_cont (m : Motion T v q y p) (h : Sweep T θ v) (α : ℝ) :
    ContinuousOn (component α θ y p) (Icc 0 T) :=
  (m.cy.mul (continuous_cos.comp_continuousOn (h.cont.sub (continuousOn_const (c := α))))).add (m.cp.mul (continuous_sin.comp_continuousOn (h.cont.sub (continuousOn_const (c := α)))))

lemma Motion.component_deriv (m : Motion T v q y p) (h : Sweep T θ v) (α t : ℝ)
    (ht : t ∈ Ioo 0 T) :
    HasDerivAt (component α θ y p) (v t * q t * sin (θ t - α)) t := by
  have dt := (h.speed t ht).sub_const α
  convert ((m.dy t ht).mul dt.cos).add ((m.dp t ht).mul dt.sin) using 1
  · rfl
  · ring

/-- Subtracting a reference level c under the derivative amounts to
adding c times a cosine at the endpoints. -/
lemma Motion.component_floor (m : Motion T v q y p) (h : Sweep T θ v) (hT : 0 ≤ T)
    {c α : ℝ} (hc : ∀ t ∈ Ioo 0 T, 0 ≤ (q t - c) * sin (θ t - α)) :
    c * cos α ≤ component α θ y p T + c * cos (θ T - α) := by
  let G := fun t => component α θ y p t + c * cos (θ t - α)
  have hg : ContinuousOn G (Icc 0 T) :=
    (m.component_cont h α).add ((continuous_cos.comp_continuousOn (h.cont.sub (continuousOn_const (c := α)))).const_mul c)
  have hd (t : ℝ) (ht : t ∈ Ioo 0 T) :
      HasDerivAt G (v t * ((q t - c) * sin (θ t - α))) t := by
    convert (m.component_deriv h α t ht).add (((h.speed t ht).sub_const α).cos.const_mul c) using 1
    ring
  have hh := rising hg hd (fun t ht => mul_nonneg (h.forward t ht) (hc t ht))
    (left_mem_Icc.mpr hT) (right_mem_Icc.mpr hT) hT
  simpa [G, component, m.y0, m.p0, h.start] using hh

lemma Capped.ordered (d : Capped T K θ q) (h : Sweep T θ v)
    {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (hst : θ s ≤ θ t) :
    0 ≤ q t - q s ∧ q t - q s ≤ K * (θ t - θ s) := by
  rcases le_total s t with hst'|h_ts
  · exact d.change hs.1 hst' ht.2
  have ha := (h.monotone ht hs h_ts).antisymm hst
  have hq := d.change ht.1 h_ts hs.2
  rw [ha, sub_self, mul_zero] at hq
  rw [ha, sub_self, mul_zero]
  constructor <;> linarith [hq.1,hq.2]

/-- Every component no more than a quarter-turn from both arc ends is
nonnegative, even if its direction lies outside the arc. -/
lemma Motion.forward_component (m : Motion T v q y p) (h : Sweep T θ v)
    (d : Capped T K θ q) (hT : 0 ≤ T) {α : ℝ}
    (h₁ : θ T - π/2 ≤ α) (h₂ : α ≤ π/2) :
    0 ≤ (y T + q T) * cos (θ T - α) + p T * sin (θ T - α) := by
  have hθ := (h.range (right_mem_Icc.mpr hT)).1
  let β := min (θ T) (max α 0)
  have hβ : β ∈ Icc (θ 0) (θ T) := by
    rw [h.start]
    exact ⟨le_min hθ (le_max_right _ _),min_le_left _ _⟩
  obtain ⟨s, hs, hsβ⟩ := intermediate_value_Icc hT h.cont hβ
  have hd (t : ℝ) (ht : t ∈ Ioo 0 T) : 0 ≤ (q t - q s) * sin (θ t - α) := by
    have ht' := Ioo_subset_Icc_self ht
    obtain ⟨ht₀, htT⟩ := h.range ht'
    rcases le_total α (θ t) with ha|ha
    · have hst : θ s ≤ θ t := by rw [hsβ]; exact min_le_of_right_le (max_le ha ht₀)
      exact mul_nonneg (d.ordered h hs ht' hst).1
        (sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [pi_pos]))
    · have hts : θ t ≤ θ s := by rw [hsβ]; exact le_min htT (le_max_of_le_left ha)
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith [(d.ordered h ht' hs hts).1])
        (sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith [pi_pos]))
  have hq₀ := (d.change le_rfl hs.1 hs.2).1
  rw [d.start, sub_zero] at hq₀
  have hqT := (d.change hs.1 hs.2 le_rfl).1
  have ha := mul_nonneg hq₀ (cos_nonneg_of_mem_Icc (x := α) ⟨by linarith,h₂⟩)
  have hb := mul_nonneg hqT (cos_nonneg_of_mem_Icc (x := θ T - α) ⟨by linarith,by linarith⟩)
  have he := m.component_floor h hT hd
  unfold component at he
  linarith

theorem Motion.direction (m : Motion T v q y p) (h : Sweep T θ v)
    (d : Capped T K θ q) (hT : 0 ≤ T) (hW : θ T ≤ π) :
    0 ≤ p T ∧ 0 ≤ (y T + q T) * sin (θ T) - p T * cos (θ T) := by
  have ha := m.forward_component h d hT (α := θ T - π/2) le_rfl (by linarith)
  have hb := m.forward_component h d hT (α := π/2) (by linarith) le_rfl
  rw [show θ T - (θ T - π/2) = π/2 by ring, cos_pi_div_two, sin_pi_div_two] at ha
  rw [cos_sub_pi_div_two, sin_sub_pi_div_two] at hb
  constructor <;> linarith

/-- In a half-turn the inverse radius can only decrease. -/
theorem Motion.inverse_antitone (m : Motion T v q y p) (h : Sweep T θ v)
    (d : Capped T K θ q) (hW : θ T ≤ π) : AntitoneOn y (Icc 0 T) := by
  have hd (t : ℝ) (ht : t ∈ Ioo 0 T) :
      HasDerivAt (fun s => -y s) (v t * p t) t := by
    simpa using! (m.dy t ht).neg
  have hh (t : ℝ) (ht : t ∈ Ioo 0 T) : 0 ≤ v t * p t := by
    have hp := ((m.restrict ht.2.le).direction (h.restrict ht.2.le) (d.restrict ht.2.le)
      ht.1.le ((h.range (Ioo_subset_Icc_self ht)).2.trans hW)).1
    exact mul_nonneg (h.forward t ht) hp
  intro s hs t ht hst
  exact neg_le_neg_iff.mp (rising m.cy.neg hd hh hs ht hst)

end OrbitLoss
