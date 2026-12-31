import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Finite probability mixtures and deterministic queries

Each atom represents a possible switch time. Repeated times are
allowed. A query returns a real expectation under the same law at
each step. The entire next question can depend on that real number.
-/

namespace Population
open Filter Set
open scoped Topology
noncomputable section

abbrev Probe := ℝ → ℝ
abbrev Reader := Probe → ℝ

structure Mix where
  size : ℕ
  time : Fin size → ℝ
  weight : Fin size → ℝ
  positive : ∀ i, 0 < weight i
  mass : ∑ i, weight i = 1

namespace Mix

def mean (p : Mix) (f : Probe) := ∑ i, p.weight i * f (p.time i)

def Supported (p : Mix) (s : Set ℝ) : Prop := ∀ i, p.time i ∈ s

def variance (p : Mix) (f : Probe) := p.mean (fun t => (f t - p.mean f)^2)

theorem const (p : Mix) (a : ℝ) : p.mean (fun _ => a) = a := by
  rw [mean, ← Finset.sum_mul, p.mass, one_mul]

theorem add (p : Mix) (f g : Probe) :
    p.mean (fun t => f t + g t) = p.mean f + p.mean g := by
  simp only [mean, mul_add, Finset.sum_add_distrib]

theorem scale (p : Mix) (a : ℝ) (f : Probe) :
    p.mean (fun t => a * f t) = a * p.mean f := by
  simp only [mean, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem affine (p : Mix) (a b : ℝ) (f : Probe) :
    p.mean (fun t => a * f t + b) = a * p.mean f + b := by
  rw [p.add (fun t => a * f t) (fun _ => b), p.scale, p.const]

theorem mono (p : Mix) {f g : Probe} (h : ∀ i, f (p.time i) ≤ g (p.time i)) :
    p.mean f ≤ p.mean g :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (p.positive i).le

theorem congr (p : Mix) {f g : Probe} (h : ∀ i, f (p.time i) = g (p.time i)) :
    p.mean f = p.mean g :=
  Finset.sum_congr rfl fun i _ => by rw [h i]

theorem variance_eq (p : Mix) (f : Probe) :
    p.variance f = p.mean (fun t => (f t)^2) - (p.mean f)^2 := by
  calc
    _ = p.mean (fun t => (f t)^2 + (-2 * p.mean f * f t + (p.mean f)^2)) :=
      p.congr fun i => by ring
    _ = _ := by
      rw [p.add (fun t => (f t)^2) (fun t => -2 * p.mean f * f t + (p.mean f)^2),
        p.affine]
      ring

end Mix

/-- A deterministic sequence of n scalar probes. No regularity is
imposed on the rule that selects the next probe from prior answers. -/
def Survey : ℕ → Type :=
  Nat.rec (motive := fun _ => Type) Unit (fun _ rest => Probe × (ℝ → rest))

namespace Survey

def done : Survey 0 := ()

def ask {n : ℕ} (f : Probe) (next : ℝ → Survey n) : Survey (n+1) :=
  (f, next)

theorem unpack {n : ℕ} (a : Survey (n+1)) :
    ∃ (f : Probe) (next : ℝ → Survey n), a = ask f next := by
  change Probe × (ℝ → Survey n) at a
  exact ⟨a.1,a.2,rfl⟩

theorem empty (a : Survey 0) : a = done := by
  change Unit at a
  cases a
  rfl

def answers {n : ℕ} : Survey n → Reader → Fin n → ℝ :=
  Nat.rec (motive := fun m => Survey m → Reader → Fin m → ℝ)
    (fun _ _ => Fin.elim0)
    (fun m prev (a : Probe × (ℝ → Survey m)) E =>
      Fin.cons (E a.1) (prev (a.2 (E a.1)) E)) n

theorem answers_ask {n : ℕ} (f : Probe) (next : ℝ → Survey n) (E : Reader) :
    (ask f next).answers E = Fin.cons (E f) ((next (E f)).answers E) := rfl

def Each (P : Probe → Prop) {n : ℕ} : Survey n → Prop :=
  Nat.rec (motive := fun m => Survey m → Prop)
    (fun _ => True) (fun m prev (a : Probe × (ℝ → Survey m)) =>
      P a.1 ∧ ∀ x, prev (a.2 x)) n

def Regular (c : ℝ) {n : ℕ} (a : Survey n) := a.Each (fun f => ContinuousAt f c)

theorem regular_ask {n : ℕ} (c : ℝ) (f : Probe) (next : ℝ → Survey n) :
    (ask f next).Regular c = (ContinuousAt f c ∧ ∀ x, (next x).Regular c) := rfl

def fixed {n : ℕ} : (Fin n → Probe) → Survey n :=
  Nat.rec (motive := fun m => (Fin m → Probe) → Survey m)
    (fun _ => done) (fun _ prev f => ask (f 0) (fun _ => prev (fun i => f i.succ))) n

theorem fixed_succ {n : ℕ} (f : Fin (n+1) → Probe) :
    fixed f = ask (f 0) (fun _ => fixed (n := n) (fun i => f i.succ)) := rfl

theorem fixed_regular {n : ℕ} {c : ℝ} (f : Fin n → Probe) (h : ∀ i, ContinuousAt (f i) c) :
    (fixed f).Regular c := by
  induction n with
  | zero => trivial
  | succ n ih =>
    rw [fixed_succ, regular_ask]
    exact ⟨h 0, fun _ => ih _ fun i => h i.succ⟩

theorem fixed_answers {n : ℕ} (f : Fin n → Probe) (E : Reader) :
    (fixed f).answers E = fun i => E (f i) := by
  induction n with
  | zero => funext i; exact Fin.elim0 i
  | succ n ih =>
    rw [fixed_succ, answers_ask]
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · rw [Fin.cons_succ, ih]

end Survey
end
end Population
