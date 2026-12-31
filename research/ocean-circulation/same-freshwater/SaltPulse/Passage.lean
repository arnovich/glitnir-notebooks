import SaltPulse.Ocean
import SaltPulse.Gap

/-!
# First passage in the full model

Below the target the physical solution solves the bounded extension, and
conversely. In particular crossing decisions on the full model are equivalent,
including the exact boundary case. Terminal values above the target need
not agree after reversal.
-/
noncomputable section
namespace SaltPulse
open Set MeasureTheory

variable {b k W R T : ℝ} {x y q : ℝ → ℝ}

theorem pulse_well_posed (hT : 0 ≤ W+R) (a : Admissible b k W R q) :
    ∃ x, Pulse (W+R) q x ∧ ∀ y, Pulse (W+R) q y → EqOn x y (Icc 0 (W+R)) := by
  let M := 8+k^2
  have K : 8 ≤ M := le_add_of_nonneg_right (sq_nonneg _)
  apply ocean_well_posed K hT ⟨le_rfl,by linarith⟩ a.integrable
  intro t ht
  obtain ⟨u,v⟩ := a.bounds t ht
  unfold M
  exact ⟨by linarith [sq_nonneg b],by nlinarith [sq_nonneg (k^2)]⟩

theorem pulse_low (hT : 0 ≤ T) (nn : ∀ t ∈ Icc 0 T, 0 ≤ q t)
    (h : Pulse T q x) : ∀ t ∈ Icc 0 T, -1 ≤ x t := by
  apply h.floor ⟨le_rfl,hT⟩ h.start.ge
  intro t ht p
  rw [ocean_low (by linarith : x t ≤ 4)]
  exact add_nonneg (sq_nonneg _) (nn t ht)

/-- Once above any threshold below 4, the state cannot finish below it
while the elevated input continues. -/
theorem pulse_persists (nn : ∀ t ∈ Icc 0 T, 0 ≤ q t)
    (h : Pulse T q x) {t d : ℝ} (ht : t ∈ Icc 0 T) (hd : d ≤ 4) (hx : d ≤ x t) :
    d ≤ x T := by
  apply h.floor ht hx _ T ⟨ht.2,le_rfl⟩
  intro u hu p
  rw [ocean_low (p.le.trans hd)]
  exact add_nonneg (sq_nonneg _) (nn u ⟨ht.1.trans hu.1,hu.2⟩)

theorem pulse_hit (hT : 0 ≤ T) (nn : ∀ t ∈ Icc 0 T, 0 ≤ q t) (h : Pulse T q x) :
    (∃ t ∈ Icc 0 T, x t = 1) ↔ 1 ≤ x T := by
  constructor
  · rintro ⟨t,ht,eq⟩
    exact pulse_persists nn h ht (by norm_num : (1:ℝ) ≤ 4) eq.ge
  · intro H
    exact intermediate_value_Icc hT (h.cont hT) (show (1:ℝ) ∈ Icc (x 0) (x T)
      from ⟨by rw [h.start]; norm_num,H⟩)

theorem forward_pulse (hT : 0 ≤ T) (nn : ∀ t ∈ Icc 0 T, 0 ≤ q t)
    (h : Solution T q x) (hi : x T ≤ 4) : Pulse T q x := by
  have m := h.rising (fun t ht => add_nonneg (D_nonneg _) (nn t ht))
  apply h.replace
  intro t ht
  have l := m (show (0:ℝ) ∈ Icc 0 T from ⟨le_rfl,hT⟩) ht ht.1
  rw [h.start] at l
  have u := (m ht (show T ∈ Icc (0:ℝ) T from ⟨hT,le_rfl⟩) ht.2).trans hi
  rw [ocean_low u,D_eq ⟨by linarith,u⟩]

theorem same_side (hT : 0 ≤ W+R) (a : Admissible b k W R q)
    (h : Solution (W+R) q x) (g : Pulse (W+R) q y) :
    (1 ≤ x (W+R) ↔ 1 ≤ y (W+R)) ∧ (1 < x (W+R) ↔ 1 < y (W+R)) := by
  have nn := fun t ht => (sq_nonneg _).trans (a.bounds t ht).1
  have T : W+R ∈ Icc 0 (W+R) := ⟨hT,le_rfl⟩
  rcases le_or_gt (x (W+R)) 4 with X|X
  · obtain ⟨z,_,uniq⟩ := pulse_well_posed hT a
    have H := (uniq x (forward_pulse hT nn h X)).symm.trans (uniq y g)
    rw [H T]
    simp
  · have Y : 1 < y (W+R) := by
      by_contra! p
      have L := pulse_low hT nn g
      have B : Solution (W+R) q y := by
        apply g.replace
        intro t ht
        have u : y t ≤ 4 := le_of_not_gt fun d => by
          linarith [pulse_persists nn g ht (le_refl 4) d.le]
        rw [ocean_low u,D_eq ⟨by linarith [L t ht],u⟩]
      have eq := Evolution.agree D_lipschitz hT a.integrable h B T
      linarith
    have x' : 1 < x (W+R) := by linarith
    exact ⟨iff_of_true x'.le Y.le,iff_of_true x' Y⟩

/-- Some admissible full-model pulse reaches the stated comparison. -/
def Can (b k W R : ℝ) (p : ℝ → Prop) : Prop :=
  ∃ q x, Admissible b k W R q ∧ Pulse (W+R) q x ∧ p (x (W+R))

/-- Every admissible full-model pulse reaches the stated comparison. -/
def Must (b k W R : ℝ) (p : ℝ → Prop) : Prop :=
  ∀ q x, Admissible b k W R q → Pulse (W+R) q x → p (x (W+R))

private theorem transfer (hT : 0 ≤ W+R) {p : ℝ → Prop}
    (eq : ∀ {q x y}, Admissible b k W R q → Solution (W+R) q x →
      Pulse (W+R) q y → (p (x (W+R)) ↔ p (y (W+R)))) :
    (Can b k W R p ↔ Possible b k W R p) ∧ (Must b k W R p ↔ Forced b k W R p) := by
  constructor <;> constructor
  · rintro ⟨q,y,a,g,v⟩
    obtain ⟨x,h,_⟩ := well_posed hT a.integrable
    exact ⟨q,x,a,h,(eq a h g).mpr v⟩
  · rintro ⟨q,x,a,h,v⟩
    obtain ⟨y,g,_⟩ := pulse_well_posed hT a
    exact ⟨q,y,a,g,(eq a h g).mp v⟩
  · intro u q x a h
    obtain ⟨y,g,_⟩ := pulse_well_posed hT a
    exact (eq a h g).mpr (u q y a g)
  · intro u q y a g
    obtain ⟨x,h,_⟩ := well_posed hT a.integrable
    exact (eq a h g).mp (u q x a h)

/-- Shape-independent thresholds for the unmodified absolute-value model. -/
theorem full_thresholds {c e : ℝ} (hb : 0 < b) (hk : b < k) (hw : 0 ≤ W) (hr : 0 ≤ R)
    (hc : c ∈ Icc (0:ℝ) 1) (C : W = 2*(travel b 1 - travel b c))
    (he : e ∈ Icc (0:ℝ) 1) (E : W = 2*travel b e) :
    (Can b k W R (1 ≤ ·) ↔ 2*travel k c ≤ R) ∧
    (Can b k W R (1 < ·) ↔ 2*travel k c < R) ∧
    (Must b k W R (1 ≤ ·) ↔ 2*(travel k 1 - travel k e) ≤ R) ∧
    (Must b k W R (1 < ·) ↔ 2*(travel k 1 - travel k e) < R) := by
  have T := add_nonneg hw hr
  have L := transfer (b:=b) (k:=k) (p:=(1 ≤ ·)) T (fun a h g => (same_side T a h g).1)
  have U := transfer (b:=b) (k:=k) (p:=(1 < ·)) T (fun a h g => (same_side T a h g).2)
  rw [L.1,U.1,L.2,U.2]
  exact sharp hb hk hw hr hc C he E

#print axioms full_thresholds
end SaltPulse
