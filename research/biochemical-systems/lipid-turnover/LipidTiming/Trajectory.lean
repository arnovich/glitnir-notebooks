import LipidTiming.Blend
import LipidTiming.Flow

/-! # An explicit trajectory between two sampled compositions

The source follows the line segment between two interior compositions.
For each class, the mass and first moment of its timing profile give the
two cumulative weights of these endpoints. Dividing by the total weight
then gives the course and its differential equation.
-/

namespace LipidTiming
noncomputable section

open Set

variable {ι : Type*} [Fintype ι] {r D H : ℝ} {u v : ι → ℝ}

private def segment (u v : ι → ℝ) (t : ℝ) (i : ι) : ℝ := (1 - t) * u i + t * v i

private theorem segment_bounds {t : ℝ} (ht : t ∈ unit) (a b : ℝ) :
    min a b ≤ (1 - t) * a + t * b ∧ (1 - t) * a + t * b ≤ max a b := by
  have ht' := sub_nonneg.mpr ht.2
  constructor
  · linarith only [mul_le_mul_of_nonneg_left (min_le_left a b) ht',
      mul_le_mul_of_nonneg_left (min_le_right a b) ht.1]
  · linarith only [mul_le_mul_of_nonneg_left (le_max_left a b) ht',
      mul_le_mul_of_nonneg_left (le_max_right a b) ht.1]

private theorem segment_inside (hu : Inside u) (hv : Inside v) {t : ℝ} (ht : t ∈ unit) :
    Inside (segment u v t) := by
  refine ⟨fun i => (lt_min (hu.1 i) (hv.1 i)).trans_le (segment_bounds ht _ _).1, ?_⟩
  simp only [segment, Finset.sum_add_distrib, ← Finset.mul_sum]
  exact (segment_bounds ht _ _).2.trans_lt (max_lt hu.2 hv.2)

omit [Fintype ι] in
private theorem segment_range
    (limits : ∀ i, u i ≤ H * v i ∧ v i ≤ H * u i) (i : ι) :
    ∀ t ∈ unit, min (u i) (v i) ≤ segment u v t i ∧
      segment u v t i ≤ H * min (u i) (v i) := by
  intro t ht
  obtain ⟨low, high⟩ := segment_bounds ht (u i) (v i)
  refine ⟨low, high.trans ?_⟩
  rcases le_total (u i) (v i) with h | h
  · rw [max_eq_right h, min_eq_left h]
    exact (limits i).2
  · rw [max_eq_left h, min_eq_right h]
    exact (limits i).1

private theorem primitive_nonneg {A a : ℝ → ℝ} (start : A 0 = 0)
    (der : ∀ t, HasDerivAt A (a t) t) (pos : ∀ t ∈ unit, 0 ≤ a t) :
    ∀ t ∈ unit, 0 ≤ A t := by
  have mono : MonotoneOn A unit := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun t _ => (der t).continuousAt.continuousWithinAt)
      (fun t _ => (der t).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    rw [(der t).deriv]
    exact pos t (interior_subset ht)
  intro t ht
  simpa only [start] using mono (left_mem_Icc.mpr zero_le_one) ht ht.1

/-- The nonnegative weights of the two source endpoints sum to F. -/
private theorem weights {F P f : ℝ → ℝ} (start : F 0 = 0 ∧ P 0 = 0)
    (der : ∀ t, HasDerivAt F (f t) t) (mom : ∀ t, HasDerivAt P (t * f t) t)
    (pos : ∀ t ∈ unit, 0 < f t) (t : ℝ) (ht : t ∈ unit) :
    0 ≤ F t - P t ∧ 0 ≤ P t := by
  constructor
  · apply primitive_nonneg (A := F - P) (a := fun s => f s - s * f s)
      (by simp [start.1, start.2]) (fun s => (der s).sub (mom s)) _ t ht
    intro s hs
    exact sub_nonneg.mpr (mul_le_of_le_one_left (pos s hs).le hs.2)
  · exact primitive_nonneg (a := fun s => s * f s) start.2 mom
      (fun s hs => mul_nonneg hs.1 (pos s hs).le) t ht

private theorem state_pool {x : ι → ℝ} {F P : ℝ} (hr : 0 < r ∧ r < 1)
    (hx : Inside x) (hu : Inside u) (hv : Inside v) (hw : 0 < r + (1 - r) * F)
    (h : 0 ≤ F - P ∧ 0 ≤ P) :
    Pool (fun i => (r * x i + (1 - r) * ((F - P) * u i + P * v i)) / (r + (1 - r) * F)) := by
  have left := sub_nonneg.mpr hr.2.le
  constructor
  · intro i
    exact div_nonneg (add_nonneg (mul_nonneg hr.1.le (hx.1 i).le)
      (mul_nonneg left (add_nonneg (mul_nonneg h.1 (hu.1 i).le)
        (mul_nonneg h.2 (hv.1 i).le)))) hw.le
  · simp only [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [div_le_iff₀ hw, one_mul]
    have incoming : (F - P) * (∑ i, u i) + P * (∑ i, v i) ≤ F := by
      linarith only [mul_le_mul_of_nonneg_left hu.2.le h.1,
        mul_le_mul_of_nonneg_left hv.2.le h.2]
    exact add_le_add (mul_le_of_le_one_right hr.1.le hx.2.le)
      (mul_le_mul_of_nonneg_left incoming left)

/-- For one class, carry the initial composition and the integrated affine
input in the numerator. The denominator is the clock weight. -/
private theorem make_course {x y : ι → ℝ} {F P f : ℝ → ℝ}
    (hr : 0 < r ∧ r < 1) (hx : Inside x) (hu : Inside u) (hv : Inside v)
    (start : F 0 = 0 ∧ P 0 = 0) (stop : F 1 = 1)
    (der : ∀ t, HasDerivAt F (f t) t) (mom : ∀ t, HasDerivAt P (t * f t) t)
    (pos : ∀ t ∈ unit, 0 < f t) (cont : Continuous f)
    (target : ∀ i, y i = r * x i + (1 - r) * ((1 - P 1) * u i + P 1 * v i)) :
    ∃ p : Clock r, (∀ t, p.f t = (1 - r) * f t) ∧ Nonempty (Course p (segment u v) x y) := by
  let w (t : ℝ) := r + (1 - r) * F t
  let N (t : ℝ) (i : ι) := r * x i + (1 - r) * ((F t - P t) * u i + P t * v i)
  have dw (t : ℝ) : HasDerivAt w ((1 - r) * f t) t :=
    ((der t).const_mul (1 - r)).const_add r
  have dN (t : ℝ) (i : ι) : HasDerivAt (fun s => N s i)
      ((1 - r) * f t * segment u v t i) t := by
    have a := ((der t).sub (mom t)).mul_const (u i)
    have b := (mom t).mul_const (v i)
    convert ((a.add b).const_mul (1 - r)).const_add (r * x i) using 1
    unfold segment
    ring
  have wp (t : ℝ) (ht : t ∈ unit) : 0 < w t := by
    obtain ⟨hl, hm⟩ := weights start der mom pos t ht
    exact add_pos_of_pos_of_nonneg hr.1
      (mul_nonneg (sub_nonneg.mpr hr.2.le) (by linarith only [hl, hm]))
  have w0 : w 0 = r := by simp [w, start.1]
  have w1 : w 1 = 1 := by simp [w, stop]
  let p : Clock r := {
    w := w
    f := fun t => (1 - r) * f t
    continuous := fun t _ => (dw t).continuousAt.continuousWithinAt
    smooth := (continuous_const.mul cont).continuousOn
    start := w0
    stop := w1
    pos := wp
    rising := fun t ht => mul_nonneg (sub_nonneg.mpr hr.2.le) (pos t ht).le
    derivative := fun t _ => dw t }
  have law (t : ℝ) (ht : t ∈ unit) (i : ι) :
      HasDerivAt (fun s => N s i / w s) (p.rate t * (segment u v t i - N t i / w t)) t := by
    have ne := (wp t ht).ne'
    convert (dN t i).div (dw t) ne using 1
    change ((1 - r) * f t / w t) * (segment u v t i - N t i / w t) = _
    field_simp
  refine ⟨p, fun _ => rfl, ⟨⟨fun t i => N t i / w t, ?_, ?_, ?_, ?_, ?_⟩⟩⟩
  · funext i
    simp [N, w0, start.1, start.2, hr.1.ne']
  · funext i
    simp only [N, w1, stop, div_one]
    exact (target i).symm
  · exact fun t ht => state_pool hr hx hu hv (wp t ht) (weights start der mom pos t ht)
  · exact fun i t ht => (law t ht i).continuousAt.continuousWithinAt
  · exact fun t ht i => law t (Ioo_subset_Icc_self ht) i

/-- An affine source has a simple response for any admissible kernel.
The two first moments alone determine the two endpoints. -/
theorem using_kernel {x y : Row ι} {M : ℝ} (k : Kernel D M)
    (hr : 0 < r ∧ r < 1) (hx : Interior x) (hu : Inside u) (hv : Inside v)
    (limits : ∀ i, u i ≤ H * v i ∧ v i ≤ H * u i)
    (first : ∀ i, y.pe i = r * x.pe i + (1 - r) * ((1 - k.P 1) * u i + k.P 1 * v i))
    (second : ∀ i, y.pg i = r * x.pg i + (1 - r) * ((1 - k.Q 1) * u i + k.Q 1 * v i)) :
    ∃ g : Gap r x y, (g.Active ∧ g.Skew D ∧ g.Range H) ∧
      (∀ t i, g.z t i = (1 - t) * u i + t * v i) ∧
      (∀ t, g.pe.f t = (1 - r) * k.f t) ∧ (∀ t, g.pg.f t = (1 - r) * k.g t) := by
  obtain ⟨pe, hf, ⟨a⟩⟩ := make_course hr hx.1 hu hv ⟨k.start.1, k.start.2.2.1⟩ k.stop.1
    k.first k.momentPE (fun t ht => (k.pos t ht).1) k.smooth.1 first
  obtain ⟨pg, hg, ⟨b⟩⟩ := make_course hr hx.2 hu hv ⟨k.start.2.1, k.start.2.2.2⟩ k.stop.2.1
    k.second k.momentPG (fun t ht => (k.pos t ht).2) k.smooth.2 second
  have pool (t : ℝ) (ht : t ∈ unit) : Pool (segment u v t) := by
    obtain ⟨hp, hs⟩ := segment_inside hu hv ht
    exact ⟨fun i => (hp i).le, hs.le⟩
  have cont (i : ι) : ContinuousOn (fun t => segment u v t i) unit :=
    (((continuous_const.sub continuous_id).mul continuous_const).add
      (continuous_id.mul continuous_const)).continuousOn
  have scale := sub_pos.mpr hr.2
  refine ⟨⟨segment u v, pool, cont, pe, pg, a, b⟩, ⟨?_, ?_, ?_⟩, fun _ _ => rfl, hf, hg⟩
  · intro t ht
    refine ⟨div_pos ?_ (pe.pos t ht), div_pos ?_ (pg.pos t ht), segment_inside hu hv ht⟩
    · rw [hf]
      exact mul_pos scale (k.pos t ht).1
    · rw [hg]
      exact mul_pos scale (k.pos t ht).2
  · intro t ht
    change pe.f t ≤ D * pg.f t ∧ pg.f t ≤ D * pe.f t
    rw [hf, hg, mul_left_comm D, mul_left_comm D (1 - r) (k.f t)]
    exact ⟨mul_le_mul_of_nonneg_left (k.compare t ht).1 scale.le,
      mul_le_mul_of_nonneg_left (k.compare t ht).2 scale.le⟩
  · exact fun i => ⟨min (u i) (v i), le_min (hu.1 i).le (hv.1 i).le, segment_range limits i⟩

/-- A strict joint bound admits a common affine source and two positive
rates on the entire gap. Both clocks retain exactly the same fraction. -/
theorem realize {x y z : Row ι} (hr : 0 < r ∧ r < 1) (hx : Interior x)
    (hd : 1 < D) (hh : 1 < H) (match' : Matched (trade D H) z)
    (eq : Replaced r x y z) : ∃ g : Gap r x y, g.Active ∧ g.Skew D ∧ g.Range H := by
  obtain ⟨n, u, v, hn, hu, hv, limits, means⟩ := blend hd hh match'
  let k := polyKernel hd n hn
  have den : 0 < reach D n + 1 := by linarith [reach_pos hd hn]
  have first (i : ι) : y.pe i = r * x.pe i + (1 - r) * ((1 - k.P 1) * u i + k.P 1 * v i) := by
    rw [(eq i).1, (means i).1, k.stop.2.2.1]
    field_simp
    ring
  have second (i : ι) : y.pg i = r * x.pg i + (1 - r) * ((1 - k.Q 1) * u i + k.Q 1 * v i) := by
    rw [(eq i).2, (means i).2, k.stop.2.2.2]
    field_simp
    ring
  obtain ⟨g, result, _⟩ := using_kernel k hr hx hu hv limits first second
  exact ⟨g, result⟩

end
end LipidTiming
