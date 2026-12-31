import Population.Correction

/-! # Exact matching under deterministic adaptive measurement -/

namespace Population
open Filter Set
open scoped Topology
noncomputable section

namespace Reserve
variable {s : Set ℝ} {c B : ℝ} (p : Reserve s c B)

def start (s : Set ℝ) (c B u : ℝ) (small : B < 1) (hu : u ∈ s) : Reserve s c B where
  n := 1
  pin := 0
  loc := fun _ => u
  mem := fun _ => hu
  w := fun _ _ => 1-B
  cont := fun _ => continuousAt_const
  pos := fun _ => sub_pos.mpr small
  total := fun _ => by simp

/-- All future answers along the chosen branch are constant in t.
A new branch needs no advance commitment to its probes. -/
theorem resolve {n : ℕ} (a : Survey n) (regular : a.Regular c) (bp : 0 < B) :
    ∃ q : Reserve s c B, q.n ≤ p.n + n ∧ p.Keeps q ∧
      ∀ t ∈ s, ∀ u ∈ s, a.answers (q.eval t) = a.answers (q.eval u) := by
  induction n generalizing p with
  | zero =>
    exact ⟨p, le_rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨f,next,rfl⟩ := a.unpack
    rw [Survey.regular_ask] at regular
    obtain ⟨q, count, keep, flat⟩ := p.extend bp f regular.1
    let x := q.eval (q.loc q.pin) f
    obtain ⟨r, size, later, stable⟩ := ih q (next x) (regular.2 x)
    have answer (t : ℝ) (ht : t ∈ s) : r.eval t f = x :=
      (later f flat t ht).trans (flat _ ht _ (q.mem q.pin))
    refine ⟨r, by omega, p.trans keep later, ?_⟩
    intro t ht u hu
    rw [Survey.answers_ask, Survey.answers_ask, answer t ht, answer u hu, stable t ht u hu]

theorem near : ∀ᶠ t in 𝓝 c, ∀ i, 0 < p.w i t :=
  eventually_all.mpr fun i => continuousAt_const.eventually_lt (p.cont i) (p.pos i)

/-- Positive weights produce an actual probability law. -/
theorem realize (bp : 0 < B) (t : ℝ) (ht : t ∈ s) (good : ∀ i, 0 < p.w i t) :
    ∃ m : Mix, m.size = p.n+1 ∧ m.Supported s ∧ m.mean = p.eval t := by
  let m : Mix := {
    size := p.n+1
    time := Fin.cons t p.loc
    weight := Fin.cons B (fun i => p.w i t)
    positive := by
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact bp
      · simpa only [Fin.cons_succ] using good j
    mass := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, p.total]
      ring }
  refine ⟨m, rfl, ?_, ?_⟩
  · intro i
    change @Fin.cons p.n (fun _ => ℝ) t p.loc i ∈ s
    refine Fin.cases ?_ (fun j => ?_) i
    · exact ht
    · simpa only [Fin.cons_succ] using p.mem j
  · funext f
    change (∑ i : Fin (p.n+1), @Fin.cons p.n (fun _ => ℝ) B (fun j => p.w j t) i *
      f (@Fin.cons p.n (fun _ => ℝ) t p.loc i)) = _
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, eval]

end Reserve

/-- Open on both ends, with the classification boundary removed. -/
def sides (l c r : ℝ) := Ioo l c ∪ Ioo c r

def above (c t : ℝ) : ℝ := if c < t then 1 else 0

theorem above_range (c t : ℝ) : above c t ∈ Icc (0 : ℝ) 1 := by
  unfold above
  split <;> norm_num

structure OnSides (l c r : ℝ) (n : ℕ) (p q : Mix) : Prop where
  left : p.Supported (sides l c r)
  right : q.Supported (sides l c r)
  few : p.size ≤ n+2
  same : p.size = q.size

/-- A deterministic rule may decide the next continuous scalar probe
from every preceding exact answer. Still, for every positive tolerance
some pair agrees along the entire branch and lies almost entirely on
opposite sides of c. There is no atom at c. -/
theorem adaptive {l c r ε : ℝ} (lc : l < c) (cr : c < r)
    {n : ℕ} (a : Survey n) (regular : a.Regular c) (ep : 0 < ε) :
    ∃ p q : Mix, OnSides l c r n p q ∧ a.answers p.mean = a.answers q.mean ∧
      1-ε < q.mean (above c) - p.mean (above c) := by
  let B := 1 - min (ε/3) (1/3)
  have bp : 0 < B := by unfold B; linarith only [min_le_right (ε/3) (1/3)]
  have small : B < 1 := sub_lt_self _ (lt_min (by positivity) (by norm_num))
  have gap : 1-ε < B-(1-B) := by
    unfold B
    linarith only [min_le_left (ε/3) (1/3 : ℝ), ep]
  let s := sides l c r
  have ul : (l+c)/2 ∈ s := Or.inl ⟨by linarith, by linarith⟩
  let z := Reserve.start s c B _ small ul
  obtain ⟨w, count, _, flat⟩ := z.resolve a regular bp
  have nearL : ∀ᶠ t in 𝓝[<] c, t ∈ Ioo l c := Ioo_mem_nhdsLT lc
  have nearR : ∀ᶠ t in 𝓝[>] c, t ∈ Ioo c r := Ioo_mem_nhdsGT cr
  obtain ⟨t, ht, pt⟩ := (nearL.and (w.near.filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨u, hu, pu⟩ := (nearR.and (w.near.filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨p, np, sp, fp⟩ := w.realize bp t (Or.inl ht) pt
  obtain ⟨q, nq, sq, fq⟩ := w.realize bp u (Or.inr hu) pu
  change w.n ≤ 1+n at count
  refine ⟨p, q, ⟨sp, sq, by omega, np.trans nq.symm⟩, ?_, ?_⟩
  · rw [fp, fq, flat t (Or.inl ht) u (Or.inr hu)]
  have low : q.mean (above c) ≥ B := by
    rw [fq, Reserve.eval, show above c u = 1 from by simp [above, hu.1], mul_one]
    exact le_add_of_nonneg_right <| Finset.sum_nonneg fun i _ =>
      mul_nonneg (pu i).le (above_range _ _).1
  have high : p.mean (above c) ≤ 1-B := by
    rw [fp, Reserve.eval, show above c t = 0 from by simp [above, ht.2.not_gt], mul_zero,
      zero_add, ← w.total t]
    exact Finset.sum_le_sum fun i _ => mul_le_of_le_one_right (pt i).le (above_range _ _).2
  linarith only [gap, low, high]

end
end Population
