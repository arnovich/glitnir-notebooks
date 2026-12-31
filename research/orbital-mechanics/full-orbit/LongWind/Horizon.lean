import LongWind.Delayed
import LongWind.Far

/-!
# A counterexample at every deadline beyond the first period

The profile, admissible cap and guaranteed miss all have explicit
formulas. The cap may shrink with the chosen deadline.
-/

noncomputable section
namespace LongWind
open OrbitLoss Set Real

def excess (T : ℝ) := (T-2*π)/4

def allowance (T : ℝ) :=
  if T ≤ 4*π then (excess T)^3/20000 else 1/(10000*T)

def margin (T F : ℝ) :=
  if T ≤ 4*π then F*(excess T)^3/10 else F/4

def exampleWind (T F : ℝ) :=
  if T ≤ 4*π then Near.target (excess T) F else Far.target T F

variable {T F : ℝ} {q θ r p : ℝ → ℝ}

lemma allowance_pos (ht : 2*π < T) : 0 < allowance T := by
  have hh : 0 < T := by linarith [pi_pos]
  have hu : 0 < excess T := by unfold excess; linarith
  unfold allowance
  split <;> positivity

lemma margin_pos (ht : 2*π < T) (hf : 0 < F) : 0 < margin T F := by
  have hu : 0 < excess T := by unfold excess; linarith
  unfold margin
  split <;> positivity

lemma near (ht : 2*π < T) (hu : T ≤ 4*π) (hf : F ∈ Ioc 0 (allowance T)) :
    Near.Window (excess T) F :=
  ⟨by unfold excess; linarith, by unfold excess; linarith,
    hf.1,by simpa only [allowance,ite_eq_left hu] using hf.2⟩

lemma far (hu : 4*π < T) (hf : F ∈ Ioc 0 (allowance T)) : Far.Window T F := by
  have ht : 0 < T := by linarith [pi_pos]
  have h := hf.2
  rw [allowance,ite_eq_right hu.not_ge,le_div_iff₀ (by positivity)] at h
  exact ⟨hu.le,hf.1,by linarith⟩

lemma budget_le (ht : 2*π < T) (hf : F ∈ Ioc 0 (allowance T)) : budget F ≤ 1 := by
  rcases le_or_gt T (4*π) with he|he
  · exact (near ht he hf).feasible
  exact (far he hf).feasible

/-- Two active intervals cannot reproduce even the radial state, with
no restriction on the terminal polar angle. -/
theorem obstruction (ht : 2*π < T) (hf : F ∈ Ioc 0 (allowance T)) :
    Capped T F id (exampleWind T F) ∧ exampleWind T F T = budget F ∧
    ∃ θ r p, Newton T θ (exampleWind T F) r p ∧
    ∀ q φ R P, Pulses T F q → q T = budget F → Newton T φ q R P →
      margin T F < |r T-R T| + |p T-P T| := by
  rcases le_or_gt T (4*π) with he|he
  · have h := Near.no_two (near ht he hf)
    rw [show Near.deadline (excess T) = T by unfold Near.deadline excess; ring] at h
    simpa only [exampleWind,margin,ite_eq_left he] using h
  simpa only [exampleWind,margin,ite_eq_right he.not_ge] using Far.no_two (far he hf)

/-- At every such deadline, two full-rate pulses with the right loss
are physically possible. Any qualifying pair has a solution. -/
theorem paired (ht : 2*π < T) (hf : F ∈ Ioc 0 (allowance T)) :
    (∃ q, Pulses T F q ∧ q T = budget F) ∧
    ∀ q, Pulses T F q → q T = budget F →
      Capped T F id q ∧ ∃ θ r p, Newton T θ q r p := by
  have hh : 0 ≤ T := by linarith [pi_pos]
  constructor
  · have h : Times T 0 π (T-π) T := by constructor <;> linarith [pi_pos]
    refine ⟨program 0 F 0 π (T-π) T,⟨_,_,_,_,h,fun _ _ => rfl⟩,?_⟩
    rw [h.finish,budget]
    ring
  exact fun _ k e => ⟨k.bound hh hf.1.le,k.realized hh hf.1.le e (budget_le ht hf)⟩

/-- The gap also applies directly to the delayed two-pulse family
parameterized by an initial wait and two amounts of capacity. -/
theorem excludes_delayed (ht : 2*π < T) (hf : F ∈ Ioc 0 (allowance T))
    (z : Newton T θ (exampleWind T F) r p) {d a b : ℝ} (hd : d ∈ Icc 0 T)
    (ha : a ∈ Icc 0 (budget F)) (hb : b ∈ Icc 0 (F*(T-d)-budget F))
    {φ R P : ℝ → ℝ} (m : Newton T φ (delayed F (budget F) d a b) R P) :
    margin T F < |r T-R T| + |p T-P T| := by
  obtain ⟨k,e⟩ := delayed_intervals hf.1 hd ha hb
  obtain ⟨d₀,e₀,_,_,_,n,h⟩ := obstruction ht hf
  have hu : 0 ≤ T := by linarith [pi_pos]
  have w := of_cap hf.1.le d₀ (e₀.trans_le (budget_le ht hf))
  obtain ⟨_,er,ep⟩ := unique hu w n z
  have hh := h _ _ _ _ k e m
  rw [er (right_mem_Icc.mpr hu),ep (right_mem_Icc.mpr hu)] at hh
  exact hh

end LongWind
