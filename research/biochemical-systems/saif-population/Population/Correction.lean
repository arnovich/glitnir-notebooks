import Population.Mixture

/-! # Preserving earlier answers when adding one probe

A moving point t carries mass B. The remaining weights are continuous
at c and positive there. Only points near c will be used to realize
probability laws. The formulas for other t can have signed weights.
-/

namespace Population
open Filter Set
open scoped Topology
noncomputable section

structure Reserve (s : Set ℝ) (c B : ℝ) where
  n : ℕ
  pin : Fin n
  loc : Fin n → ℝ
  mem : ∀ i, loc i ∈ s
  w : Fin n → ℝ → ℝ
  cont : ∀ i, ContinuousAt (w i) c
  pos : ∀ i, 0 < w i c
  total : ∀ t, ∑ i, w i t = 1 - B

namespace Reserve
variable {s : Set ℝ} {c B : ℝ} (p : Reserve s c B)

def eval (t : ℝ) (f : Probe) := B * f t + ∑ i, p.w i t * f (p.loc i)

def Flat (f : Probe) : Prop := ∀ t ∈ s, ∀ u ∈ s, p.eval t f = p.eval u f

def Keeps (q : Reserve s c B) : Prop :=
  ∀ f, p.Flat f → ∀ t ∈ s, q.eval t f = p.eval t f

theorem continuous {f : Probe} (hf : ContinuousAt f c) :
    ContinuousAt (fun t => p.eval t f) c := by
  refine (continuousAt_const.mul hf).add ?_
  exact tendsto_finsetSum _ fun i _ => (p.cont i).tendsto.mul tendsto_const_nhds

theorem preserves {q : Reserve s c B} (h : p.Keeps q) {f : Probe} (flat : p.Flat f) :
    q.Flat f := by
  intro t ht u hu
  rw [h f flat t ht, h f flat u hu, flat t ht u hu]

theorem trans {q r : Reserve s c B} (h : p.Keeps q) (k : q.Keeps r) : p.Keeps r := by
  intro f flat t ht
  exact (k f (p.preserves h flat) t ht).trans (h f flat t ht)

/-- Signed changes at the old locations. Combined with B at u they
add no mass, and change a probe f by eval(u,f)−eval(pin,f). -/
def dir (u : ℝ) (i : Fin p.n) :=
  p.w i u - p.w i (p.loc p.pin) - if i = p.pin then B else 0

theorem dir_sum (u : ℝ) : ∑ i, p.dir u i = -B := by
  simp [dir, Finset.sum_sub_distrib, p.total]

theorem effect (u : ℝ) (f : Probe) :
    B * f u + ∑ i, p.dir u i * f (p.loc i) = p.eval u f - p.eval (p.loc p.pin) f := by
  simp only [dir, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, eval]
  ring

theorem room (u : ℝ) : ∃ a : ℝ, 0 < a ∧ ∀ i, 0 < p.w i c + a * p.dir u i := by
  have good : ∀ᶠ a : ℝ in 𝓝 0, ∀ i, 0 < p.w i c + a * p.dir u i := by
    refine eventually_all.mpr fun i => ?_
    have cont : ContinuousAt (fun a : ℝ => p.w i c + a * p.dir u i) 0 :=
      continuousAt_const.add (continuousAt_id.mul continuousAt_const)
    exact continuousAt_const.eventually_lt cont (by simpa using p.pos i)
  have pos : ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a := self_mem_nhdsWithin
  exact (pos.and
    (good.filter_mono nhdsWithin_le_nhds)).exists

/-- Add a new location with mass B times a continuous scalar r. -/
def patch (bp : 0 < B) (u : ℝ) (hu : u ∈ s) (r : ℝ → ℝ)
    (cr : ContinuousAt r c) (rp : 0 < r c)
    (old : ∀ i, 0 < p.w i c + r c * p.dir u i) : Reserve s c B where
  n := p.n + 1
  pin := 0
  loc := Fin.cons u p.loc
  mem := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact hu
    · simpa only [Fin.cons_succ] using p.mem j
  w := Fin.cons (fun t => r t * B) (fun i t => p.w i t + r t * p.dir u i)
  cont := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact cr.mul continuousAt_const
    · simp only [Fin.cons_succ]
      exact (p.cont j).add (cr.mul continuousAt_const)
  pos := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact mul_pos rp bp
    · simpa only [Fin.cons_succ] using old j
  total := by
    intro t
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Finset.sum_add_distrib, ← Finset.mul_sum,
      p.total, p.dir_sum]
    ring

theorem patch_eval (bp : 0 < B) (u : ℝ) (hu : u ∈ s) (r : ℝ → ℝ)
    (cr : ContinuousAt r c) (rp : 0 < r c)
    (old : ∀ i, 0 < p.w i c + r c * p.dir u i) (t : ℝ) (f : Probe) :
    (p.patch bp u hu r cr rp old).eval t f =
      p.eval t f + r t * (p.eval u f - p.eval (p.loc p.pin) f) := by
  rw [← p.effect, eval]
  change B * f t + (∑ i : Fin (p.n+1),
    (@Fin.cons p.n (fun _ => ℝ → ℝ) (fun v => r v * B)
      (fun j v => p.w j v + r v * p.dir u j) i t) * f (@Fin.cons p.n (fun _ => ℝ) u p.loc i)) = _
  rw [Fin.sum_univ_succ]
  simp only [eval, Fin.cons_zero, Fin.cons_succ, add_mul,
    mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- A new question either already has a constant answer, or it
supplies a direction along which its variation can be canceled. -/
theorem extend (bp : 0 < B) (f : Probe) (hf : ContinuousAt f c) :
    ∃ q : Reserve s c B, q.n ≤ p.n + 1 ∧ p.Keeps q ∧ q.Flat f := by
  by_cases same : ∀ u ∈ s, p.eval u f = p.eval (p.loc p.pin) f
  · exact ⟨p, Nat.le_succ _, fun _ _ _ _ => rfl, fun t ht u hu =>
      (same t ht).trans (same u hu).symm⟩
  push Not at same
  obtain ⟨u, hu, ne⟩ := same
  let d := p.eval u f - p.eval (p.loc p.pin) f
  have dn : d ≠ 0 := sub_ne_zero.mpr ne
  obtain ⟨a, ap, good⟩ := p.room u
  let r (t : ℝ) := a + (p.eval c f - p.eval t f) / d
  have cr : ContinuousAt r c :=
    continuousAt_const.add ((continuousAt_const.sub (p.continuous hf)).div_const _)
  have atc : r c = a := by simp [r]
  have rp : 0 < r c := by rwa [atc]
  have old : ∀ i, 0 < p.w i c + r c * p.dir u i := by rwa [atc]
  refine ⟨p.patch bp u hu r cr rp old, le_rfl, ?_, ?_⟩
  · intro g flat t _
    rw [patch_eval, flat u hu _ (p.mem p.pin), sub_self, mul_zero, add_zero]
  · intro t _ v _
    rw [patch_eval, patch_eval]
    change p.eval t f + r t * d = p.eval v f + r v * d
    unfold r
    rw [add_mul, add_mul, div_mul_cancel₀ _ dn, div_mul_cancel₀ _ dn]
    ring

end Reserve
end
end Population
