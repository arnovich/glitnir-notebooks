import SaltPulse.Bounds

/-!
# Sharp possibilities and guarantees

The two witnesses are symmetric pulses. They spend exactly W at the low
level and R at the high level. Each witness rests on existence and the
three-leg identity. No optimizer or trajectory is postulated.
-/
noncomputable section
namespace SaltPulse
open Set MeasureTheory

variable {b k W R c e : ℝ} {x : ℝ → ℝ}

/-- Calculate the two switch locations from the low-level time alone.
They are unique since the travel clock is strictly increasing. -/
theorem switches (hb : 0 < b) (hw : 0 ≤ W) (hmax : W ≤ 2*travel b 1) :
    ∃ c ∈ Icc (0:ℝ) 1, ∃ e ∈ Icc (0:ℝ) 1,
      W = 2*(travel b 1 - travel b c) ∧ W = 2*travel b e := by
  have I := intermediate_value_Icc (show (0:ℝ) ≤ 1 by norm_num) (travel_cont hb).continuousOn
  rw [travel_zero] at I
  obtain ⟨c,hc,C⟩ := I (show travel b 1 - W/2 ∈ Icc 0 (travel b 1) from
    ⟨by linarith,by linarith⟩)
  obtain ⟨e,he,E⟩ := I (show W/2 ∈ Icc 0 (travel b 1) from ⟨by linarith,by linarith⟩)
  exact ⟨c,hc,e,he,by linarith,by linarith⟩

private theorem clocks {v z : ℝ} (hv : 0 < v) (hz : z ∈ Icc (0:ℝ) 1) :
    P v (-z) - P v (-1) = travel v 1 - travel v z ∧
    P v z - P v (-z) = 2*travel v z ∧
    P v 1 - P v z = travel v 1 - travel v z := by
  rw [P_eq hv (show -z ∈ Icc (-4:ℝ) 4 from ⟨by linarith [hz.2],by linarith [hz.1]⟩),
    P_eq hv (show z ∈ Icc (-4:ℝ) 4 from ⟨by linarith [hz.1],by linarith [hz.2]⟩),
    P_eq hv (show (-1:ℝ) ∈ Icc (-4:ℝ) 4 by norm_num),
    P_eq hv (show (1:ℝ) ∈ Icc (-4:ℝ) 4 by norm_num),travel_neg,travel_neg]
  exact ⟨by ring,by ring,rfl⟩

/-- Putting all high forcing in the middle attains the possibility bound. -/
theorem middle (hb : 0 < b) (hk : b < k) (hw : 0 ≤ W) (hr : 0 ≤ R)
    (hc : c ∈ Icc (0:ℝ) 1) (C : W = 2*(travel b 1 - travel b c))
    (h : Solution (W+R) (sandwich b k W R) x) :
    (1 ≤ x (W+R) ↔ 2*travel k c ≤ R) ∧
    (1 < x (W+R) ↔ 2*travel k c < R) := by
  have K := hb.trans hk
  obtain ⟨l,m,r⟩ := legs hb K hw hr h
  obtain ⟨a,_,d⟩ := clocks hb hc
  have f := (clocks K hc).2.1
  have s := (P_strict hb).injective (show P b (x (W/2)) = P b (-c) by linarith)
  rw [s] at m
  have E : P b (x (W+R)) - P b 1 = P b (x (W/2+R)) - P b c := by linarith
  have F : P k (x (W/2+R)) - P k c = R - 2*travel k c := by linarith
  constructor
  · rw [← (P_strict hb).le_iff_le,← sub_nonneg,E,sub_nonneg,(P_strict hb).le_iff_le,
      ← (P_strict K).le_iff_le,← sub_nonneg,F,sub_nonneg]
  · rw [← (P_strict hb).lt_iff_lt,← sub_pos,E,sub_pos,(P_strict hb).lt_iff_lt,
      ← (P_strict K).lt_iff_lt,← sub_pos,F,sub_pos]

/-- Putting half the high forcing at each end attains the guarantee bound. -/
theorem edges (hb : 0 < b) (hk : b < k) (hw : 0 ≤ W) (hr : 0 ≤ R)
    (he : e ∈ Icc (0:ℝ) 1) (E : W = 2*travel b e)
    (h : Solution (W+R) (sandwich k b R W) x) :
    (1 ≤ x (W+R) ↔ 2*(travel k 1 - travel k e) ≤ R) ∧
    (1 < x (W+R) ↔ 2*(travel k 1 - travel k e) < R) := by
  have K := hb.trans hk
  obtain ⟨a,_,d⟩ := clocks K he
  have f := (clocks hb he).2.1
  rw [add_comm W R] at h ⊢
  obtain ⟨l,m,r⟩ := legs K hb hr hw h
  have p := P_strict K
  have u := P_strict hb
  have neg (H : R < 2*(travel k 1 - travel k e)) : x (R+W) < 1 := by
    have H₁ : x (R/2) < -e := p.lt_iff_lt.mp (by linarith)
    have H₂ : x (R/2+W) < e := u.lt_iff_lt.mp (by linarith [u H₁])
    exact p.lt_iff_lt.mp (by linarith [p H₂])
  have pos (H : 2*(travel k 1 - travel k e) < R) : 1 < x (R+W) := by
    have H₁ : -e < x (R/2) := p.lt_iff_lt.mp (by linarith)
    have H₂ : e < x (R/2+W) := u.lt_iff_lt.mp (by linarith [u H₁])
    exact p.lt_iff_lt.mp (by linarith [p H₂])
  rcases lt_trichotomy R (2*(travel k 1 - travel k e)) with H|H|H
  · exact ⟨iff_of_false (neg H).not_ge H.not_ge,iff_of_false (neg H).not_gt H.not_gt⟩
  · have one := (endpoint K hb hr hw h (p:=-e) (m:=e) (y:=1)
      (by linarith) (by linarith) (by linarith)).2.2
    rw [one,← H]
    simp
  · exact ⟨iff_of_true (pos H).le H.le,iff_of_true (pos H) H⟩

/-- Some admissible history has this terminal property. -/
def Possible (b k W R : ℝ) (p : ℝ → Prop) : Prop :=
  ∃ q x, Admissible b k W R q ∧ Solution (W+R) q x ∧ p (x (W+R))

/-- Every admissible history has this terminal property. -/
def Forced (b k W R : ℝ) (p : ℝ → Prop) : Prop :=
  ∀ q x, Admissible b k W R q → Solution (W+R) q x → p (x (W+R))

/-- The two thresholds, each with a separate strict version. -/
theorem sharp (hb : 0 < b) (hk : b < k) (hw : 0 ≤ W) (hr : 0 ≤ R)
    (hc : c ∈ Icc (0:ℝ) 1) (C : W = 2*(travel b 1 - travel b c))
    (he : e ∈ Icc (0:ℝ) 1) (E : W = 2*travel b e) :
    (Possible b k W R (1 ≤ ·) ↔ 2*travel k c ≤ R) ∧
    (Possible b k W R (1 < ·) ↔ 2*travel k c < R) ∧
    (Forced b k W R (1 ≤ ·) ↔ 2*(travel k 1 - travel k e) ≤ R) ∧
    (Forced b k W R (1 < ·) ↔ 2*(travel k 1 - travel k e) < R) := by
  have T := add_nonneg hw hr
  have A := middle_admitted hb hk hw hr
  have B := edges_admitted hb hk hw hr
  obtain ⟨x,hx,_⟩ := well_posed T A.integrable
  obtain ⟨y,hy,_⟩ := well_posed T B.integrable
  obtain ⟨Mx,Mx'⟩ := middle hb hk hw hr hc C hx
  obtain ⟨My,My'⟩ := edges hb hk hw hr he E hy
  refine ⟨⟨?_,fun H => ⟨_,x,A,hx,Mx.mpr H⟩⟩,
    ⟨?_,fun H => ⟨_,x,A,hx,Mx'.mpr H⟩⟩,
    ⟨fun H => My.mp (H _ _ B hy),?_⟩,⟨fun H => My'.mp (H _ _ B hy),?_⟩⟩
  · rintro ⟨q,z,a,h,l⟩
    exact le_of_not_gt fun H => (all_below hb hk T a h hc C).1 H |>.not_ge l
  · rintro ⟨q,z,a,h,l⟩
    exact lt_of_not_ge fun H => (all_below hb hk T a h hc C).2 H |>.not_gt l
  · exact fun H _ _ a h => (all_reach hb hk T a h he E.ge).1 H
  · exact fun H _ _ a h => (all_reach hb hk T a h he E.ge).2 H

#print axioms sharp
end SaltPulse
