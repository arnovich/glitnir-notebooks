import Population.Adaptive
import Readout.Hidden
import Sampling.OneReading

/-! # A strict threshold crossing at a fixed decision time

Only the time of the capacity change varies. The canonical trajectory
for each time is chosen from the existence theorem. Uniqueness on the
physical interval removes any dependence on that choice.
-/

namespace Population
open SAIF Sampling Readout Set
noncomputable section

def path (a : ℝ) : ℝ → State :=
  if h : a ∈ Icc (0 : ℝ) 100 then (resources_at a h).choose else 0

def free (t a : ℝ) := path a t 1
def occupied (t a : ℝ) := path a t 4
def report (β t a : ℝ) := free t a + β * occupied t a

def inBand (y : ℝ) : ℝ := if y ∈ Icc (9/5 : ℝ) (11/5) then 1 else 0

def tracking (T a : ℝ) := inBand (free T a)

theorem path_valid {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 100) : ResourceBounds a (path a) := by
  simp only [path, ha, dite_true]
  exact (resources_at a ha).choose_spec

theorem path_eq {a : ℝ} {X : ℝ → State} (ha : a ∈ Icc (0 : ℝ) 100)
    (hx : ResourceBounds a X) : EqOn (path a) X (Icc 0 100) :=
  (path_valid ha).unique X hx.run fun t ht => kappa_pos.trans_le (hx.denominator t ht)

/-- A zero coordinate on a nondegenerate interval has zero rate throughout. -/
private theorem zero_rate {a b : ℝ} {X : ℝ → State} (hab : a < b) (sol : solves 2 a b X)
    (i : Fin 5) (zero : ∀ t ∈ Icc a b, X t i = 0) :
    ∀ t ∈ Icc a b, field 2 (X t) i = 0 := by
  intro t ht
  exact (uniqueDiffOn_Icc hab t ht).eq_deriv _
    (hasDerivWithinAt_pi.mp (sol t ht) i)
    ((hasDerivWithinAt_const t (Icc a b) (0 : ℝ)).congr zero (zero t ht))

/-- If equality held at the query, the earlier trajectory would
have zero occupancy throughout the positive mismatch interval. The
binding, output and precursor equations then contradict positive supply. -/
theorem strict_free {a b T : ℝ} {X Y : ℝ → State} (w : Recent a b T X Y)
    (ab : a < b) (bt : b ≤ T) : X T 1 < Y T 1 := by
  have endpt : T ∈ Icc a T := ⟨ab.le.trans bt, le_rfl⟩
  by_contra! h
  have no : C X Y T ≤ 0 := by linarith only [w.orderRatio endpt, free_gap X Y T, h]
  have sub : Icc a b ⊆ Icc a (100 : ℝ) := Icc_subset_Icc le_rfl w.hb.2
  have sol : solves 2 a b X := fun t ht => (w.hx.run.right t (sub ht)).mono sub
  have c0 : ∀ t ∈ Icc a b, X t 4 = 0 := by
    intro t ht
    have low := (w.hx.after t (sub ht) 4).1
    have zero : Y t 4 ≤ 0 := (w.hy.before t ⟨w.ha.1.trans ht.1, ht.2⟩ 4).2
    have past := w.history (show t ∈ Icc a T from ⟨ht.1, ht.2.trans bt⟩)
    unfold C at past no
    linarith only [past, low, zero, no]
  have y0 : ∀ t ∈ Icc a b, X t 1 = 0 := by
    intro t ht
    have rate := zero_rate ab sol 4 c0 t ht
    change X t 1 * (2-X t 4) - X t 4 - X t 4/5 = 0 at rate
    rw [c0 t ht] at rate
    linarith only [rate]
  have p0 : ∀ t ∈ Icc a b, X t 0 = 0 := by
    intro t ht
    have rate := zero_rate ab sol 1 y0 t ht
    change X t 0 - X t 1 - (X t 1 * (2-X t 4) - X t 4) = 0 at rate
    rw [c0 t ht, y0 t ht] at rate
    linarith only [rate]
  have ha := left_mem_Icc.mpr ab.le
  have rate : control (X a) - X a 0 = 0 := zero_rate ab sol 0 p0 a ha
  have supply : 0 < control (X a) :=
    div_pos (mul_pos alpha_pos kappa_pos) (kappa_pos.trans_le (w.hx.denominator a w.ha))
  linarith only [supply, rate, p0 a ha]

/-- Every load change is in the recent window [l,T]. -/
structure Window (l T : ℝ) : Prop where
  start : 0 ≤ l
  stop : T ≤ 100
  short : T-l ≤ 1/10

namespace Window
variable {l T t a b : ℝ} (w : Window l T)
include w

theorem sub : Icc l T ⊆ Icc (0 : ℝ) 100 := Icc_subset_Icc w.start w.stop

theorem pair (ha : a ∈ Icc l T) (hb : b ∈ Icc l T) (ab : a ≤ b) :
    Recent a b T (path a) (path b) :=
  ⟨⟨w.sub ha, w.sub hb, path_valid (w.sub ha), path_valid (w.sub hb), ab⟩,
    w.stop, by linarith only [ha.1, w.short]⟩

theorem strict : StrictMonoOn (free T) (Icc l T) := by
  intro a ha b hb ab
  exact strict_free (w.pair ha hb ab.le) ab hb.2

theorem order (ht : t ∈ Icc (0 : ℝ) T) (ha : a ∈ Icc l T) (hb : b ∈ Icc l T)
    (ab : a ≤ b) : free t b - free t a ∈ Icc 0 (26/5 * (b-a)) ∧
      occupied t a - occupied t b ∈ Icc 0 (26/5 * (b-a)) := by
  have r := w.pair ha hb ab
  rcases le_total t a with before | after
  · have eq := r.sharedStart ⟨ht.1, before⟩
    simp only [free, occupied, eq, sub_self]
    exact ⟨⟨le_rfl, by linarith⟩, ⟨le_rfl, by linarith⟩⟩
  have time : t ∈ Icc a T := ⟨after, ht.2⟩
  exact ⟨⟨sub_nonneg.mpr (r.freeOrder time), by
    unfold free
    linarith only [r.qPos time, free_gap (path a) (path b) t, r.occBound t time]⟩,
    r.cPos time, r.occBound t time⟩

theorem continuous (ht : t ∈ Icc (0 : ℝ) T) :
    ContinuousOn (free t) (Icc l T) ∧ ContinuousOn (occupied t) (Icc l T) := by
  constructor <;> rw [Metric.continuousOn_iff] <;> intro a ha ε ep <;>
    refine ⟨ε/6, by positivity, ?_⟩ <;> intro b hb h <;> rw [Real.dist_eq] at h ⊢ <;>
    obtain ⟨lo, hi⟩ := abs_lt.mp h <;> apply abs_lt.mpr <;> rcases le_total a b with ab | ba
  · obtain ⟨x,y⟩ := (w.order ht ha hb ab).1
    constructor <;> linarith
  · obtain ⟨x,y⟩ := (w.order ht hb ha ba).1
    constructor <;> linarith
  · obtain ⟨x,y⟩ := (w.order ht ha hb ab).2
    constructor <;> linarith
  · obtain ⟨x,y⟩ := (w.order ht hb ha ba).2
    constructor <;> linarith

theorem reading (β : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
    ContinuousOn (report β t) (Icc l T) :=
  (w.continuous ht).1.add (continuousOn_const.mul (w.continuous ht).2)

end Window
end
end Population
