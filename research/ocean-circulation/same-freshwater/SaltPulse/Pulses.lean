import SaltPulse.Clock

/-!
# Front, middle, and back

The two extremal histories use the same time at each level.
More strongly, the integrals of **every** function of the level agree.
The admissible class also allows intermediate levels and arbitrarily
many switches. W and R are the equivalent low and high times determined
by duration and total exposure.
-/
noncomputable section
namespace SaltPulse
open Set MeasureTheory

/-- All pulses in the level range with the specified total, including
non-binary and non-piecewise-continuous pulses. -/
structure Admissible (b k W R : ℝ) (q : ℝ → ℝ) : Prop where
  integrable : IntervalIntegrable q volume 0 (W+R)
  bounds : ∀ t ∈ Icc 0 (W+R), q t ∈ Icc (b^2) (k^2)
  exposure : dose q (W+R) = W*b^2 + R*k^2

/-- Place the duration B at level v² in the middle.
The first and last intervals each have length A/2 and level u². -/
def sandwich (u v A B t : ℝ) : ℝ :=
  if t ∈ Ioo (A/2) (A/2+B) then v^2 else u^2

variable {u v A B b k W R : ℝ} {x : ℝ → ℝ}

theorem left_flat (u v A B : ℝ) {t : ℝ} (ht : t ∈ Ioo 0 (A/2)) :
    sandwich u v A B t = u^2 :=
  ite_eq_right (fun h => ht.2.not_ge h.1.le)

theorem mid_flat (u v A B : ℝ) {t : ℝ} (ht : t ∈ Ioo (A/2) (A/2+B)) :
    sandwich u v A B t = v^2 := ite_eq_left ht

theorem right_flat (u v A B : ℝ) {t : ℝ} (ht : t ∈ Ioo (A/2+B) (A+B)) :
    sandwich u v A B t = u^2 :=
  ite_eq_right (fun h => ht.1.not_ge h.2.le)

theorem symmetric (u v A B t : ℝ) :
    sandwich u v A B (A + B - t) = sandwich u v A B t := by
  have H : A+B-t ∈ Ioo (A/2) (A/2+B) ↔ t ∈ Ioo (A/2) (A/2+B) := by
    constructor <;> rintro ⟨hl,hr⟩ <;> constructor <;> linarith
  simp only [sandwich,H]

private theorem flat_integral {f : ℝ → ℝ} {a c y : ℝ} (hac : a ≤ c)
    (h : ∀ t ∈ Ioo a c, f t = y) :
    IntervalIntegrable f volume a c ∧ (∫ t in a..c, f t) = (c-a)*y := by
  have e : EqOn f (fun _ => y) (Ioo a c) := fun _ ht => h _ ht
  refine ⟨intervalIntegrable_const.congr_uIoo (by rw [uIoo_of_le hac]; exact e.symm),?_⟩
  rw [intervalIntegral.integral_congr_Ioo_of_le hac e,intervalIntegral.integral_const,smul_eq_mul]

theorem histogram (u v : ℝ) (ha : 0 ≤ A) (hb : 0 ≤ B) (g : ℝ → ℝ) :
    IntervalIntegrable (g ∘ sandwich u v A B) volume 0 (A+B) ∧
    (∫ t in (0:ℝ)..(A+B), g (sandwich u v A B t)) = A*g (u^2) + B*g (v^2) := by
  let f := g ∘ sandwich u v A B
  obtain ⟨h₁,e₁⟩ := flat_integral (f:=f) (y:=g (u^2))
    (show 0 ≤ A/2 by linarith) (fun _ h => congrArg g (left_flat u v A B h))
  obtain ⟨h₂,e₂⟩ := flat_integral (f:=f) (y:=g (v^2))
    (show A/2 ≤ A/2+B by linarith) (fun _ h => congrArg g (mid_flat u v A B h))
  obtain ⟨h₃,e₃⟩ := flat_integral (f:=f) (y:=g (u^2))
    (show A/2+B ≤ A+B by linarith) (fun _ h => congrArg g (right_flat u v A B h))
  refine ⟨(h₁.trans h₂).trans h₃,?_⟩
  change (∫ t in (0:ℝ)..(A+B), f t) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals (h₁.trans h₂) h₃,
    ← intervalIntegral.integral_add_adjacent_intervals h₁ h₂,e₁,e₂,e₃]
  ring

theorem middle_admitted (hb : 0 < b) (hk : b < k) (hw : 0 ≤ W) (hr : 0 ≤ R) :
    Admissible b k W R (sandwich b k W R) := by
  obtain ⟨h,e⟩ := histogram b k hw hr id
  refine ⟨h,?_,e⟩
  intro t _
  have H : b^2 ≤ k^2 := by nlinarith
  unfold sandwich
  split
  · exact ⟨H,le_rfl⟩
  · exact ⟨le_rfl,H⟩

theorem edges_admitted (hb : 0 < b) (hk : b < k) (hw : 0 ≤ W) (hr : 0 ≤ R) :
    Admissible b k W R (sandwich k b R W) := by
  obtain ⟨h,e⟩ := histogram k b hr hw id
  rw [add_comm R W,add_comm (R * id (k^2))] at e
  rw [add_comm R W] at h
  refine ⟨h,?_,e⟩
  intro t _
  have H : b^2 ≤ k^2 := by nlinarith
  unfold sandwich
  split
  · exact ⟨le_rfl,H⟩
  · exact ⟨H,le_rfl⟩

/-- Three exact clock increments. The formula includes zero-duration legs. -/
theorem legs (hu : 0 < u) (hv : 0 < v) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (h : Solution (A+B) (sandwich u v A B) x) :
    P u (x (A/2)) - P u (-1) = A/2 ∧
    P v (x (A/2+B)) - P v (x (A/2)) = B ∧
    P u (x (A+B)) - P u (x (A/2+B)) = A/2 := by
  have a : A/2 ∈ Icc 0 (A+B) := ⟨by linarith,by linarith⟩
  have c : A/2+B ∈ Icc 0 (A+B) := ⟨by linarith,by linarith⟩
  have p := h.leg hu ⟨le_rfl,add_nonneg ha hb⟩ a a.1 (fun _ => left_flat u v A B)
  have m := h.leg hv a c (by linarith) (fun _ => mid_flat u v A B)
  have r := h.leg hu c ⟨add_nonneg ha hb,le_rfl⟩ c.2 (fun _ => right_flat u v A B)
  rw [h.start] at p
  exact ⟨by linarith,by linarith,by linarith⟩

/-- Compare a history to a reference passage using only three exact clock readings. -/
theorem endpoint (hu : 0 < u) (hv : 0 < v) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (h : Solution (A+B) (sandwich u v A B) x)
    {p m y : ℝ} (hl : P u p - P u (-1) = A/2)
    (hm : P v m - P v p = B) (hr : P u y - P u m = A/2) :
    x (A/2) = p ∧ x (A/2+B) = m ∧ x (A+B) = y := by
  obtain ⟨l,c,r⟩ := legs hu hv ha hb h
  have a := (P_strict hu).injective (show P u (x (A/2)) = P u p by linarith)
  rw [a] at c
  have b := (P_strict hv).injective (show P v (x (A/2+B)) = P v m by linarith)
  rw [b] at r
  exact ⟨a,b,(P_strict hu).injective (by linarith)⟩

#print axioms histogram
#print axioms endpoint
end SaltPulse
