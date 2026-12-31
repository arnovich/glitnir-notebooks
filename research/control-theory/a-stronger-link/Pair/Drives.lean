import Pair.Family
import Pair.Reset

/-! # The shot as an optical experiment

Divide the centered state by 2r and read off the controls. Both controls
extend continuously outside the measured interval by their endpoint
values. Their measured energies coincide by reflection. -/
namespace Chain.Shoot
open Set
noncomputable section

variable {g K T r h v : ℝ} {w : ℝ → Point}

def pump (w : ℝ → Point) (ht : 0 < T) (t : ℝ) : ℝ :=
  let u := projIcc (-T) T (neg_le_self ht.le) t
  w u 2-w u 3

def second (w : ℝ → Point) (ht : 0 < T) (t : ℝ) : ℝ :=
  let u := projIcc (-T) T (neg_le_self ht.le) t
  w u 2+w u 3

def reference (w : ℝ → Point) (g r : ℝ) : Amplitudes :=
  ⟨fun t => (w t 0-w t 1+g)/(2*r), fun t => (w t 2-w t 3)/(2*r),
    fun t => (w t 2+w t 3)/(2*r), fun t => (w t 0+w t 1-g)/(2*r)⟩

theorem drive_values (w : ℝ → Point) (ht : 0 < T) {t : ℝ} (h : t ∈ Icc (-T) T) :
    pump w ht t = w t 2-w t 3 ∧ second w ht t = w t 2+w t 3 := by
  simp [pump,second,projIcc_of_mem _ h]

namespace Shot

theorem continuous_drives (q : Shot K T r h v w) (ht : 0 < T) :
    Continuous (pump w ht) ∧ Continuous (second w ht) := by
  have hw : ContinuousOn w (Icc (-T) T) := fun t h => (q.orbit t h).continuousWithinAt
  have hc := hw.domRestrict.comp
    (continuous_projIcc (h := neg_le_self ht.le))
  have ha := (continuous_apply 2).comp hc
  have hb := (continuous_apply 3).comp hc
  exact ⟨ha.sub hb,ha.add hb⟩

theorem follows (q : Shot K T r h v w) (ht : 0 < T) (g : ℝ) :
    Motion g K (pump w ht) (second w ht) (-T) T (reference w g r) := by
  constructor
  · intro t h
    have H := hasDerivWithinAt_pi.mp (q.orbit t h)
    refine ((((H 0).sub (H 1)).add_const g).div_const _).congr_deriv ?_
    simp only [reference,(drive_values w ht h).1]
    simp [field]
    ring
  · intro t h
    have H := hasDerivWithinAt_pi.mp (q.orbit t h)
    refine (((H 2).sub (H 3)).div_const _).congr_deriv ?_
    simp only [reference,(drive_values w ht h).1]
    simp [field]
    ring
  · intro t h
    have H := hasDerivWithinAt_pi.mp (q.orbit t h)
    refine (((H 2).add (H 3)).div_const _).congr_deriv ?_
    simp only [reference,(drive_values w ht h).2]
    simp [field]
    ring
  · intro t h
    have H := hasDerivWithinAt_pi.mp (q.orbit t h)
    refine ((((H 0).add (H 1)).sub_const g).div_const _).congr_deriv ?_
    simp only [reference,(drive_values w ht h).2]
    simp [field]
    ring

private theorem cost {p f : ℝ → ℝ} (ht : 0 < T) (hp : Continuous p)
    (hf : ∀ t ∈ Icc (-T) T, HasDerivWithinAt f ((p t)^2) (Icc (-T) T) t) :
    fluence p (-T) T = f T - f (-T) :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (neg_le_self ht.le)
    (fun t h => (hf t h).continuousWithinAt)
    (fun t h => (hf t (Ioo_subset_Icc_self h)).hasDerivAt (Icc_mem_nhds h.1 h.2))
    ((hp.pow 2).intervalIntegrable _ _)

theorem spends (q : Shot K T r h v w) (ht : 0 < T) :
    fluence (pump w ht) (-T) T = 2*w T 1 ∧ fluence (second w ht) (-T) T = 2*w T 1 := by
  obtain ⟨hp,hs⟩ := q.continuous_drives ht
  have ht' := q.symmetric T (right_mem_Icc.mpr (neg_le_self ht.le))
  constructor
  · refine (cost (f := fun t => w t 1-w t 0) ht hp ?_).trans ?_
    · intro t h
      have H := hasDerivWithinAt_pi.mp (q.orbit t h)
      refine ((H 1).sub (H 0)).congr_deriv ?_
      simp [field,(drive_values w ht h).1]
      ring
    · simp [ht',mirror]
      ring
  · refine (cost (f := fun t => w t 1+w t 0) ht hs ?_).trans ?_
    · intro t h
      have H := hasDerivWithinAt_pi.mp (q.orbit t h)
      refine ((H 1).add (H 0)).congr_deriv ?_
      simp [field,(drive_values w ht h).2]
      ring
    · simp [ht',mirror]
      ring

end Shot
end
end Chain.Shoot
