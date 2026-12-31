import LipidPanel.Alternative
import LipidPanel.DualData
import LipidPanel.Joint
import LipidPanel.JointDual
import LipidPanel.Observation
import LipidPanel.SingleDual
import LipidPanel.Subpanels
import LipidPanel.Upper

/-! # The common-replacement model on the observed series

All claims below concern the original mathematical model, including
its compositional constraints. Every lower endpoint is excluded. Every
upper endpoint has a fit. The statements leave a gap between them.
-/

namespace LipidPanel
noncomputable section

variable {ι : Type*} [Fintype ι] {n r : ℕ} {a b : ι → ℝ}
    {x y : ℕ → Row ι} {ε η : ℝ}

/-- Two series with a single calibration and independent histories. -/
def Pair (n r : ℕ) (x y : ℕ → Row ι) (ε : ℝ) : Prop :=
  ∃ a b, Fits n (factor ε) a b x ∧ Fits r (factor ε) a b y

/-- All six series with a single calibration and independent histories. -/
def Joint {d : ℕ} (e : Fin d → Fin 10) (ε : ℝ) : Prop :=
  ∃ a b, Fits 5 (factor ε) a b (Contrast.pullback e palmA) ∧
         Fits 5 (factor ε) a b (Contrast.pullback e palmB) ∧
         Fits 6 (factor ε) a b (Contrast.pullback e oleA) ∧
         Fits 4 (factor ε) a b (Contrast.pullback e oleB) ∧
         Fits 6 (factor ε) a b (Contrast.pullback e cisA) ∧
         Fits 6 (factor ε) a b (Contrast.pullback e cisB)

theorem Fits.reduced {k : ℝ} (h : Fits n k a b x) :
    Reduced n k (fun i => a i / b i) x :=
  (fits_iff_reduced h.2.1 h.2.2.1).mp h

theorem Reduced.realize {k : ℝ} (h : Reduced n k a x) :
    Fits n k a (fun _ => 1) x := by
  apply (fits_iff_reduced h.2.1 (fun _ => zero_lt_one)).mpr
  simpa only [div_one] using h

/-- A bracket rules out every smaller error up to the first endpoint,
and constructs a fit at the second endpoint. -/
def Bracket (p : ℝ → Prop) (l u : ℝ) : Prop :=
  (∀ ε, ε ≤ l → ¬ p ε) ∧ p u

private theorem pair_bracket {l u : ℝ} (hl : l < 1)
    (lo : ∀ {α}, Reduced n (factor l) α x → Reduced r (factor l) α y → False)
    (hi : ∃ α, Reduced n (factor u) α x ∧ Reduced r (factor u) α y) :
    Bracket (Pair n r x y) l u := by
  obtain ⟨α, A, B⟩ := hi
  refine ⟨?_, α, fun _ => 1, A.realize, B.realize⟩
  rintro ε he ⟨a, b, C, D⟩
  exact lo (C.weaken he hl).reduced (D.weaken he hl).reduced

theorem palmitate : Bracket (Pair 5 5 palmA palmB) 0.05 0.0562 :=
  pair_bracket (by norm_num) (fun A _ => Dual.palm A) Upper.palm_all

theorem palmitoylate : Bracket (Pair 6 4 oleA oleB) 0.07 0.077 :=
  pair_bracket (by norm_num) Dual.palmitoylate Upper.ole_all

theorem cisvaccenate : Bracket (Pair 6 6 cisA cisB) 0.048 0.0491 :=
  pair_bracket (by norm_num) Dual.cis Upper.cis_all

open Contrast

theorem palmitate_nine : Bracket (Pair 5 5 (pullback Contrast.omit palmA)
    (pullback Contrast.omit palmB)) 0.032 0.0349 :=
  pair_bracket (by norm_num) (fun A _ => Dual.palm_nine A) Upper.palm_nine

theorem palmitoylate_nine : Bracket (Pair 6 4 (pullback Contrast.omit oleA)
    (pullback Contrast.omit oleB)) 0.0335 0.0484 :=
  pair_bracket (by norm_num) Contrast.ole Upper.ole_nine

theorem cisvaccenate_nine : Bracket (Pair 6 6 (pullback Contrast.omit cisA)
    (pullback Contrast.omit cisB)) 0.04791 0.0489 :=
  pair_bracket (by norm_num) Contrast.cis Upper.cis_nine

theorem palmitate_five : Bracket (Pair 5 5 (pullback five palmA)
    (pullback five palmB)) 0.0105 0.0193 :=
  pair_bracket (by norm_num) Contrast.palm_five Upper.palm_five

theorem palmitoylate_five : Bracket (Pair 6 4 (pullback five oleA)
    (pullback five oleB)) 0.017 0.0317 :=
  pair_bracket (by norm_num) (fun A _ => Contrast.ole_five A) Upper.ole_five

theorem cisvaccenate_five : Bracket (Pair 6 6 (pullback five cisA)
    (pullback five cisB)) 0.018 0.0289 :=
  pair_bracket (by norm_num) Contrast.cis_five Upper.cis_five

theorem joint : Bracket (Joint id) 0.0982 0.1056 := by
  obtain ⟨α, ⟨A, B⟩, ⟨C, D⟩, E, F⟩ := Upper.joint_all
  refine ⟨?_, α, fun _ => 1, A.realize, B.realize, C.realize, D.realize,
    E.realize, F.realize⟩
  rintro ε he ⟨a, b, x, _, y, _⟩
  exact Dual.joint (x.weaken he (by norm_num)).reduced (y.weaken he (by norm_num)).reduced

theorem joint_nine : Bracket (Joint Contrast.omit) 0.0557 0.0652 := by
  obtain ⟨α, ⟨A, B⟩, ⟨C, D⟩, E, F⟩ := Upper.joint_nine
  refine ⟨?_, α, fun _ => 1, A.realize, B.realize, C.realize, D.realize,
    E.realize, F.realize⟩
  rintro ε he ⟨a, b, _, _, _, x, _, y⟩
  exact Dual.joint_nine (x.weaken he (by norm_num)).reduced (y.weaken he (by norm_num)).reduced

theorem joint_five : Bracket (Joint five) 0.024 0.0589 := by
  obtain ⟨α, ⟨A, B⟩, ⟨C, D⟩, E, F⟩ := Upper.joint_five
  refine ⟨?_, α, fun _ => 1, A.realize, B.realize, C.realize, D.realize,
    E.realize, F.realize⟩
  rintro ε he ⟨a, b, x, _, _, _, _, y⟩
  exact Dual.joint_five (x.weaken he (by norm_num)).reduced (y.weaken he (by norm_num)).reduced

end
end LipidPanel
