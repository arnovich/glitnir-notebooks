module

public import Turnover.Model
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Tactic.DeriveFintype

/-! A reaction acts on a linear observable by its signed change in one
event times the event rate. Taking one coordinate gives the usual ODE.
The lemmas here justify projection and the finite-time growth estimate. -/

@[expose] public section
noncomputable section
namespace Bridge

/-- Only reaction species are coordinates. Fixed concentrations and
assigned observables are kept out of the state vector. -/
inductive Species
  | fabH | fabB | acp | mal
  | a4 | a6 | a8 | a10 | a12 | a14 | a16 | a18
  | u10 | u12 | u14 | u16 | u18 | u20
  | freeB | freeC
  | b (i : Fin 6)
  | c (i : Fin 7)
  | lpa (i : Fin 4)
  | pa (i : Fin 16)
  | pl (i : Fin 16)
  deriving DecidableEq, Fintype

abbrev X := Species → ℝ
abbrev System := X → X → ℝ

def coord (i : Species) : X := fun j => if i = j then 1 else 0

def total (w x : X) := ∑ i, w i * x i

def step (lhs rhs : List Species) (v : X → ℝ) : System :=
  fun w x => ((rhs.map w).sum - (lhs.map w).sum) * v x

/-- Nonnegative kinetics, regular up to the boundary, with linear
growth of the sum of all coordinates. -/
structure Regular (F : System) : Prop where
  project : ∀ w x, total w (fun i => F (coord i) x) = F w x
  smooth : ∀ w x, 0 ≤ x → ContDiffAt ℝ 1 (F w) x
  inward : ∀ x, 0 ≤ x → ∀ i, x i = 0 → 0 ≤ F (coord i) x
  growth : ∃ K : ℝ, 0 ≤ K ∧ ∀ x, 0 ≤ x → F 1 x ≤ K * (1 + ∑ i, x i)

theorem coord_project (l : List Species) (w : X) :
    (∑ i, w i * (l.map (coord i)).sum) = (l.map w).sum := by
  induction l with
  | nil => simp
  | cons j l ih =>
    simp only [List.map_cons, List.sum_cons, mul_add, Finset.sum_add_distrib, ih]
    simp [coord]

/-- At every absent reactant the nonnegative rate vanishes. -/
structure Rate (l : List Species) (f : X → ℝ) : Prop where
  smooth : ∀ x, 0 ≤ x → ContDiffAt ℝ 1 f x
  nonneg : ∀ x, 0 ≤ x → 0 ≤ f x
  zero : ∀ x, 0 ≤ x → ∀ i ∈ l, x i = 0 → f x = 0

theorem Regular.step_of {l r : List Species} {f : X → ℝ} (hf : Rate l f)
    (hg : ∃ K : ℝ, 0 ≤ K ∧ ∀ x, 0 ≤ x →
      step l r f 1 x ≤ K * (1 + ∑ i, x i)) : Regular (step l r f) := by
  refine ⟨?_, ?_, ?_, hg⟩
  · intro w x
    simp only [total, step, ← mul_assoc, ← Finset.sum_mul, mul_sub,
      Finset.sum_sub_distrib, coord_project]
  · intro w x hx
    exact contDiffAt_const.mul (hf.smooth x hx)
  · intro x hx i hi
    by_cases h : i ∈ l
    · simp [step, hf.zero x hx i h hi]
    have he : (l.map (coord i)).sum = 0 := by
      have heq : l.map (coord i) = l.map (fun _ => (0 : ℝ)) :=
        List.map_congr_left (fun j hj => ite_eq_right (by rintro rfl; contradiction))
      simp [heq]
    have hp : 0 ≤ (r.map (coord i)).sum := by
      apply List.sum_nonneg
      intro a ha
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp ha
      simp only [coord]; split <;> norm_num
    exact mul_nonneg (sub_nonneg.mpr (he.trans_le hp)) (hf.nonneg x hx)

theorem Rate.transfer {l : List Species} {f : X → ℝ} (hf : Rate l f)
    (r : List Species) (h : r.length ≤ l.length) : Regular (step l r f) := by
  apply Regular.step_of hf
  refine ⟨0, le_rfl, ?_⟩
  intro x hx
  rw [zero_mul]
  apply mul_nonpos_of_nonpos_of_nonneg _ (hf.nonneg x hx)
  apply sub_nonpos.mpr
  simpa [show (1 : X) = fun _ => 1 from rfl, List.map_const'] using h

theorem Rate.release {l : List Species} {f : X → ℝ} (hf : Rate l f)
    (r : List Species) (i : Species) {k : ℝ} (hk : 0 ≤ k)
    (h : ∀ x, 0 ≤ x → f x ≤ k * x i) : Regular (step l r f) := by
  apply Regular.step_of hf
  refine ⟨r.length * k, mul_nonneg (by positivity) hk, ?_⟩
  intro x hx
  have he : x i ≤ ∑ j, x j := Finset.single_le_sum (fun j _ => hx j) (Finset.mem_univ i)
  have hc : (r.map (1 : X)).sum - (l.map (1 : X)).sum ≤ (r.length : ℝ) := by
    simp [show (1 : X) = fun _ => 1 from rfl, List.map_const']
  unfold step
  rw [mul_assoc (r.length : ℝ)]
  apply mul_le_mul hc _ (hf.nonneg x hx) (by positivity)
  exact (h x hx).trans (mul_le_mul_of_nonneg_left (by linarith only [he]) hk)

theorem Regular.add {F G : System} (hf : Regular F) (hg : Regular G) :
    Regular (fun w x => F w x + G w x) := by
  refine ⟨?_, fun w x hx => (hf.smooth w x hx).add (hg.smooth w x hx),
    fun x hx i hi => add_nonneg (hf.inward x hx i hi) (hg.inward x hx i hi), ?_⟩
  · intro w x
    rw [← hf.project w x, ← hg.project w x]
    simp [total, mul_add, Finset.sum_add_distrib]
  · obtain ⟨a, ha, fa⟩ := hf.growth
    obtain ⟨b, hb, fb⟩ := hg.growth
    refine ⟨a+b, add_nonneg ha hb, fun x hx => ?_⟩
    rw [add_mul]
    exact add_le_add (fa x hx) (fb x hx)

theorem Regular.sum {ι : Type} [Fintype ι] {F : ι → System} (hf : ∀ i, Regular (F i)) :
    Regular (fun w x => ∑ i, F i w x) := by
  refine ⟨?_, fun w x hx => ContDiffAt.sum fun i _ => (hf i).smooth w x hx,
    fun x hx j hj => Finset.sum_nonneg fun i _ => (hf i).inward x hx j hj, ?_⟩
  · intro w x
    simp only [total, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => (hf i).project w x
  · choose k hk hb using fun i => (hf i).growth
    refine ⟨∑ i, k i, Finset.sum_nonneg fun i _ => hk i, fun x hx => ?_⟩
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => hb i x hx

end Bridge
