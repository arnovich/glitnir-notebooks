import Readout.Basic

/-! # Comparisons along two trajectories

Split any interval at the two possible changes in capacity. All rate
arguments can then use ordinary closed-interval one-sided derivatives,
including when a change is exactly at an endpoint.
-/

namespace Sampling
open SAIF Readout Set
noncomputable section

/-- Two physical runs with the earlier change in X. -/
structure Pair (a b : ℝ) (X Y : ℝ → State) : Prop where
  ha : a ∈ Icc (0 : ℝ) 100
  hb : b ∈ Icc (0 : ℝ) 100
  hx : ResourceBounds a X
  hy : ResourceBounds b Y
  order : a ≤ b

/-- The rates on a single common segment. -/
structure Segment (X Y : ℝ → State) (l r A B : ℝ) : Prop where
  x : solves A l r X
  y : solves B l r Y
  px : ∀ t ∈ Icc l r, physical A (X t)
  py : ∀ t ∈ Icc l r, physical B (Y t)
  order : B ≤ A
  low : 0 ≤ B
  high : A ≤ 2

variable {X Y : ℝ → State} {a b s T l r A B : ℝ}

def Q (X Y : ℝ → State) (t : ℝ) := total X t - total Y t
def C (X Y : ℝ → State) (t : ℝ) := X t 4 - Y t 4
def qRate (X Y : ℝ → State) (t : ℝ) := X t 0 - Y t 0 - Q X Y t + 4/5 * C X Y t

theorem free_gap (X Y : ℝ → State) (t : ℝ) : X t 1 - Y t 1 = Q X Y t - C X Y t := by
  unfold Q C total
  ring

namespace Segment

theorem coordX (h : Segment X Y l r A B) (t : ℝ) (ht : t ∈ Icc l r) (i : Fin 5) :
    HasDerivWithinAt (fun u => X u i) (field A (X t) i) (Icc l r) t :=
  hasDerivWithinAt_pi.mp (h.x t ht) i

theorem coordY (h : Segment X Y l r A B) (t : ℝ) (ht : t ∈ Icc l r) (i : Fin 5) :
    HasDerivWithinAt (fun u => Y u i) (field B (Y t) i) (Icc l r) t :=
  hasDerivWithinAt_pi.mp (h.y t ht) i

theorem totalDiff (h : Segment X Y l r A B) (t : ℝ) (ht : t ∈ Icc l r) :
    HasDerivWithinAt (Q X Y) (qRate X Y t) (Icc l r) t := by
  convert (total_rate h.x ht).sub (total_rate h.y ht) using 1
  · rfl
  unfold qRate Q C
  ring

def vacant (X : ℝ → State) (A t : ℝ) := A - X t 4
def decay (X Y : ℝ → State) (A t : ℝ) := vacant X A t + Y t 1 + 6/5
def forcing (Y : ℝ → State) (A B t : ℝ) := (A - B) * Y t 1
def cRate (X Y : ℝ → State) (A B t : ℝ) :=
  vacant X A t * Q X Y t - decay X Y A t * C X Y t + forcing Y A B t

theorem occDiff (h : Segment X Y l r A B) (t : ℝ) (ht : t ∈ Icc l r) :
    HasDerivWithinAt (C X Y) (cRate X Y A B t) (Icc l r) t := by
  convert (h.coordX t ht 4).sub (h.coordY t ht 4) using 1
  · rfl
  change _ = X t 1 * (A - X t 4) - X t 4 - X t 4/5 -
    (Y t 1 * (B - Y t 4) - Y t 4 - Y t 4/5)
  unfold cRate decay forcing vacant Q C total
  ring

theorem vacancies (h : Segment X Y l r A B) (t : ℝ) (ht : t ∈ Icc l r) :
    vacant X A t ∈ Icc (0 : ℝ) 2 := by
  have cap : X t 4 ≤ A := (h.px t ht 4).2
  exact ⟨sub_nonneg.mpr cap, (sub_le_self A (h.px t ht 4).1).trans h.high⟩

end Segment

/-- A property passed along two sides of a cut is passed along their union. -/
private theorem split_at {P : ℝ → Prop} (d : ℝ)
    (left : ∀ l r : ℝ, s ≤ l → r ≤ T → l ≤ r → r ≤ d → P l → P r)
    (right : ∀ l r : ℝ, s ≤ l → r ≤ T → l ≤ r → d ≤ l → P l → P r)
    (st : s ≤ T) (start : P s) : P T := by
  rcases le_total T d with early | after
  · exact left s T le_rfl le_rfl st early start
  rcases le_total d s with late | before
  · exact right s T le_rfl le_rfl st late start
  exact right d T before le_rfl after le_rfl (left s d le_rfl after before le_rfl start)

namespace Pair

theorem sharedStart (p : Pair a b X Y) : EqOn X Y (Icc 0 a) := by
  have sub : Icc (0 : ℝ) a ⊆ Icc 0 b := Icc_subset_Icc le_rfl p.order
  exact phase_unique p.hx.run.left (fun t ht => (p.hy.run.left t (sub ht)).mono sub)
    (p.hx.run.start.trans p.hy.run.start.symm)
    (fun t ht => add_pos_of_pos_of_nonneg kappa_pos (p.hx.before t ht 3).1)
    (fun t ht => add_pos_of_pos_of_nonneg kappa_pos (p.hy.before t (sub ht) 3).1)
    (field_lip 0)

theorem peakY (p : Pair a b X Y) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 100) :
    Y t 1 ≤ 13/5 :=
  peak p.hb p.hy.run p.hy.before p.hy.after p.hy.material p.hy.controller t ht

/-- Propagate a scalar upper barrier over three possible phases. -/
theorem fence (p : Pair a b X Y) {f : ℝ → ℝ} (hs : 0 ≤ s) (hT : T ≤ 100)
    (start : f s ≤ 0)
    (step : ∀ l r A B : ℝ, Icc l r ⊆ Icc s T → Segment X Y l r A B →
      ∀ t ∈ Icc l r, ∃ d : ℝ, HasDerivWithinAt f d (Icc l r) t ∧ (0 < f t → d ≤ 0)) :
    ∀ t ∈ Icc s T, f t ≤ 0 := by
  have carry (l r A B : ℝ) (sl : s ≤ l) (rt : r ≤ T) (lr : l ≤ r)
      (seg : Segment X Y l r A B) (init : f l ≤ 0) : f r ≤ 0 := by
    choose! d hd sign using step l r A B (Icc_subset_Icc sl rt) seg
    exact ceiling init hd sign r ⟨lr, le_rfl⟩
  intro t ht
  apply split_at (P := fun u => f u ≤ 0) a _ _ ht.1 start
  · intro l r sl rt lr ra
    have left := Icc_subset_Icc (hs.trans sl) ra
    have right := Icc_subset_Icc (hs.trans sl) (ra.trans p.order)
    exact carry l r 0 0 sl (rt.trans ht.2) lr
      ⟨fun u hu => (p.hx.run.left u (left hu)).mono left,
       fun u hu => (p.hy.run.left u (right hu)).mono right,
       fun u hu => p.hx.before u (left hu), fun u hu => p.hy.before u (right hu),
       le_rfl, le_rfl, by norm_num⟩
  intro m n sm nt mn am init
  apply split_at (P := fun u => f u ≤ 0) b _ _ mn init
  · intro l r ml rn lr rb
    have left := Icc_subset_Icc (am.trans ml) (rn.trans (nt.trans (ht.2.trans hT)))
    have right := Icc_subset_Icc (hs.trans (sm.trans ml)) rb
    exact carry l r 2 0 (sm.trans ml) (rn.trans (nt.trans ht.2)) lr
      ⟨fun u hu => (p.hx.run.right u (left hu)).mono left,
       fun u hu => (p.hy.run.left u (right hu)).mono right,
       fun u hu => p.hx.after u (left hu), fun u hu => p.hy.before u (right hu),
       by norm_num, le_rfl, le_rfl⟩
  · intro l r ml rn lr bl
    have left := Icc_subset_Icc (am.trans ml) (rn.trans (nt.trans (ht.2.trans hT)))
    have right := Icc_subset_Icc bl (rn.trans (nt.trans (ht.2.trans hT)))
    exact carry l r 2 2 (sm.trans ml) (rn.trans (nt.trans ht.2)) lr
      ⟨fun u hu => (p.hx.run.right u (left hu)).mono left,
       fun u hu => (p.hy.run.right u (right hu)).mono right,
       fun u hu => p.hx.after u (left hu), fun u hu => p.hy.after u (right hu),
       le_rfl, by norm_num, le_rfl⟩

end Pair
end
end Sampling
