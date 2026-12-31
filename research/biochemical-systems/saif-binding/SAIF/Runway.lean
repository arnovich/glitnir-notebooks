import SAIF.Passage

/-! # Concatenating capacity intervals along time

A stage gives a number of equal-duration segments, the number of substeps
used to choose each pair of endpoints, and the final radius. A final
stationary region is optional when all questions concern early times.
-/

namespace SAIF.Tube.Strip
open Set

structure Step where
  duration : ℕ
  substeps : ℕ
  remaining : ℕ
  target : Row Ball

def stage (h n k : ℕ) (r : Row Ball) : List Step :=
  match n with
  | 0 => []
  | j+1 => ⟨h,k,j+1,r⟩ :: stage h j k r

def nextPair (B : Family) (j : Step) (x : Pair) : Pair :=
  let h := milli j.duration
  ⟨advance (dose B.low) h j.substeps x.left,
    advance (dose B.high) h j.substeps x.right,
    towards j.remaining x.radius j.target⟩

def Next (B : Family) (l : ℕ) (x : Pair) : Prop :=
  ∀ {τ t w : ℝ} {X : ℝ → State}, w ∈ Icc (0:ℝ) 1 → solves (B.capacity w) τ 100 X →
    0 ≤ τ → τ + tick l ≤ t → t ≤ 100 →
    x.near B.mode w (coord (X (τ+tick l))) →
    Meets B.goals (t-τ) (snapshot (B.capacity w) (coord (X t)))

/-- A short group of steps, ending in a change of center. -/
def passes (B : Family) (r : ℕ) (y : Pair) : List Step → ℕ → Pair → Bool
  | [], l, x => Nat.beq l r && transfer B.mode B.mode x y
  | j :: js, l, x =>
    let z := nextPair B j x
    B.check l j.duration true x z && passes B r y js (Nat.add l j.duration) z

theorem advance_group {B : Family} {steps : List Step} {l r : ℕ} {x y : Pair}
    (ok : passes B r y steps l x = true) (next : Next B r y) : Next B l x := by
  induction steps generalizing l x with
  | nil =>
    rw [passes, Bool.and_eq_true] at ok
    have eq : l = r := Nat.beq_eq.mp ok.1
    subst l
    intro τ t w X hw hs hτ ht ht' start
    exact next hw hs hτ ht ht' (transfer_ok ok.2 hw start)
  | cons j js ih =>
    rw [passes, Bool.and_eq_true] at ok
    intro τ t w X hw hs hτ ht ht' start
    have route := Family.passage ok.1 hw hs ht ht' start
    rcases lt_or_ge t (τ + tick (l+j.duration)) with early | late
    · exact route.1 early
    · exact ih ok.2 hw hs hτ late ht' (route.2 late)

theorem hold_group {B : Family} {l : ℕ} {x : Pair}
    (ok : B.check l 101000 false x x = true) : Next B l x := by
  intro τ t w X hw hs hτ ht ht' start
  apply (Family.passage ok hw hs ht ht' start).1
  rw [tick_add]
  linarith [show tick 101000 = 101 by norm_num [tick], show 0 ≤ tick l by
    unfold tick
    positivity]

theorem stop_group {B : Family} {l : ℕ} {x : Pair}
    (ok : B.goals.all (fun W => Nat.blt W.stop l) = true) : Next B l x := by
  intro τ t w X _ _ _ ht _ _ W hW hw'
  have step := tick_mono (Nat.blt_eq.mp (List.all_eq_true.mp ok W hW))
  rw [Nat.succ_eq_add_one, tick_add] at step
  linarith [hw'.2, show 0 < tick 1 by norm_num [tick]]

/-- A short path may terminate without recentering. -/
def finishes (B : Family) : List Step → ℕ → Pair → Bool
  | [], l, _ => B.goals.all (fun W => Nat.blt W.stop l)
  | j :: js, l, x =>
    let z := nextPair B j x
    B.check l j.duration true x z && finishes B js (Nat.add l j.duration) z

theorem finish_group {B : Family} {steps : List Step} {l : ℕ} {x : Pair}
    (ok : finishes B steps l x = true) : Next B l x := by
  induction steps generalizing l x with
  | nil => exact stop_group ok
  | cons j js ih =>
    rw [finishes, Bool.and_eq_true] at ok
    intro τ t w X hw hs hτ ht ht' start
    have route := Family.passage ok.1 hw hs ht ht' start
    rcases lt_or_ge t (τ + tick (l+j.duration)) with early | late
    · exact route.1 early
    · exact ih ok.2 hw hs hτ late ht' (route.2 late)

def Family.claim (B : Family) (q : Box) : Prop :=
  ∀ {τ L : ℝ} {X : ℝ → State}, 0 ≤ τ → L ∈ Icc (capacityUnit B.low) (capacityUnit B.high) →
    solves L τ 100 X → q.holds B.mode (coord (X τ)) →
    ∀ t ∈ Icc τ 100, Meets B.goals (t-τ) (snapshot L (coord (X t)))

theorem Family.prove {B : Family} {q : Box}
    (ok : Next B 0 (Pair.same q)) : B.claim q := by
  intro τ L X hτ hL hs start t ht
  have rep : ∃ w ∈ Icc (0:ℝ) 1, L = B.capacity w := by
    unfold Family.capacity
    rw [dose_mid, dose_mid]
    rcases (hL.1.trans hL.2).eq_or_lt with same | gap
    · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by unfold line; linarith [hL.1,hL.2]⟩
    · have h := sub_pos.mpr gap
      refine ⟨(L - capacityUnit B.low)/(capacityUnit B.high - capacityUnit B.low),
        ⟨div_nonneg (sub_nonneg.mpr hL.1) h.le, (div_le_iff₀ h).mpr (by linarith [hL.2])⟩, ?_⟩
      unfold line
      field_simp
      ring
  obtain ⟨w, hw, rfl⟩ := rep
  apply ok hw hs hτ _ ht.2
  · simpa only [show tick 0 = 0 by norm_num [tick], add_zero] using same_near start w
  · simpa only [show tick 0 = 0 by norm_num [tick], add_zero] using ht.1

end SAIF.Tube.Strip
