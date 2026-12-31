import Readout.Ambiguity

/-! # Common samples without a switch log

The first derivative of the total has the same formula on both sides
of the load change. The sampled history may therefore span either or
both switches without a sample at the change itself.
-/

namespace Readout
open Set SAIF Real

/-- Two candidate trajectories fit the same finite record within
an absolute error per candidate. Only samples through T are needed. -/
structure SharedRecord (X Y : ℝ → State) (T noise gap : ℝ) : Prop where
  observed : ∃ S : Finset ℝ, ∃ m : ℝ → ℝ,
    (∀ t ∈ S, |total X t - m t| ≤ noise ∧ |total Y t - m t| ≤ noise) ∧
    ∀ t ∈ Icc 0 T, ∃ l ∈ S, ∃ r ∈ S, 0 ≤ l ∧ l ≤ t ∧ t ≤ r ∧ r ≤ T ∧ r-l ≤ gap

/-- The two one-sided derivatives agree even though binding changes. -/
theorem total_rate_across {τ s : ℝ} {X : ℝ → State} (h : Run τ X)
    (hs : s ∈ Icc (0 : ℝ) 100) :
    HasDerivWithinAt (total X) (rate X s) (Icc 0 100) s := by
  rcases lt_trichotomy s τ with before | same | after
  · apply (hasDerivWithinAt_inter (Iic_mem_nhds before)).mp
    exact (total_rate h.left ⟨hs.1, before.le⟩).mono fun _ ht => ⟨ht.1.1, ht.2⟩
  · subst s
    rw [← Icc_union_Icc_eq_Icc hs.1 hs.2]
    exact (total_rate h.left ⟨hs.1, le_rfl⟩).union (total_rate h.right ⟨le_rfl, hs.2⟩)
  · apply (hasDerivWithinAt_inter (Ici_mem_nhds after)).mp
    exact (total_rate h.right ⟨after.le, hs.2⟩).mono fun _ ht => ⟨ht.2, ht.1.2⟩

/-- Add the phase bounds at the common endpoint. -/
private theorem rate_change {τ : ℝ} {X : ℝ → State}
    (hτ : τ ∈ Icc (0 : ℝ) 100) (h : ResourceBounds τ X)
    (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 100) (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 100)
    (su : s ≤ u) : |rate X u - rate X s - (u-s)| ≤ 9 * (u-s) := by
  have hp := peak hτ h.run h.before h.after h.material h.controller
  have left := phase_change (by norm_num : (0 : ℝ) ≤ 2) h.run.left h.before
    (fun t ht => hp t ⟨ht.1, ht.2.trans hτ.2⟩)
  have right := phase_change le_rfl h.run.right h.after
    (fun t ht => hp t ⟨hτ.1.trans ht.1, ht.2⟩)
  rcases le_total u τ with early | started
  · exact left s ⟨hs.1, su.trans early⟩ u ⟨hu.1, early⟩ su
  rcases le_total τ s with late | spans
  · exact right s ⟨late, hs.2⟩ u ⟨started, hu.2⟩ su
  obtain ⟨ll, lu⟩ := abs_le.mp (left s ⟨hs.1, spans⟩ τ ⟨hτ.1, le_rfl⟩ spans)
  obtain ⟨rl, ru⟩ := abs_le.mp (right τ ⟨le_rfl, hτ.2⟩ u ⟨started, hu.2⟩ started)
  exact abs_le.mpr ⟨by linarith only [ll, rl], by linarith only [lu, ru]⟩

/-- The derivative of the difference of two totals is 18-Lipschitz. -/
private theorem bracket {a b l t r e gap : ℝ} {X Y : ℝ → State}
    (ha : a ∈ Icc (0 : ℝ) 100) (hb : b ∈ Icc (0 : ℝ) 100)
    (hx : ResourceBounds a X) (hy : ResourceBounds b Y)
    (sub : Icc l r ⊆ Icc (0 : ℝ) 100) (ht : t ∈ Icc l r) (mesh : r-l ≤ gap)
    (left : |total X l - total Y l| ≤ e) (right : |total X r - total Y r| ≤ e) :
    |total X t - total Y t| ≤ e + 9/4 * gap ^ 2 := by
  have slope (s : ℝ) (hs : s ∈ Icc l r) (u : ℝ) (hu : u ∈ Icc l r) (su : s ≤ u) :
      |(rate X u - rate Y u) - (rate X s - rate Y s)| ≤ 2 * 9 * (u-s) := by
    obtain ⟨xl, xu⟩ := abs_le.mp (rate_change ha hx s (sub hs) u (sub hu) su)
    obtain ⟨yl, yu⟩ := abs_le.mp (rate_change hb hy s (sub hs) u (sub hu) su)
    exact abs_le.mpr ⟨by linarith only [xl, yu], by linarith only [xu, yl]⟩
  simpa only [sub_zero] using interval_envelope (f := fun s => total X s - total Y s)
    (d := fun s => rate X s - rate Y s) (K := 9) ht mesh (by norm_num)
    (fun s hs => ((total_rate_across hx.run (sub hs)).sub
      (total_rate_across hy.run (sub hs))).mono sub)
    (target := 0) (width := e) slope (by simpa using left) (by simpa using right)

/-- The derivative of the total difference is 18-Lipschitz.
The same absolute error bound applies to each candidate at each sample. -/
theorem shared_history {a b T noise gap : ℝ} {X Y : ℝ → State}
    (ha : a ∈ Icc (0 : ℝ) 100) (hb : b ∈ Icc (0 : ℝ) 100)
    (hx : ResourceBounds a X) (hy : ResourceBounds b Y)
    (hT : T ∈ Icc (0 : ℝ) 100) (data : SharedRecord X Y T noise gap) :
    ∀ t ∈ Icc 0 T, |total X t - total Y t| ≤ 2 * noise + 9/4 * gap ^ 2 := by
  obtain ⟨S, m, fits, covers⟩ := data.observed
  have sample (s : ℝ) (hs : s ∈ S) : |total X s - total Y s| ≤ 2 * noise := by
    obtain ⟨xl, xu⟩ := abs_le.mp (fits s hs).1
    obtain ⟨yl, yu⟩ := abs_le.mp (fits s hs).2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  intro t ht
  obtain ⟨l, hl, r, hr, sl, lt, tr, rt, mesh⟩ := covers t ht
  have sub : Icc l r ⊆ Icc (0 : ℝ) 100 := Icc_subset_Icc sl (rt.trans hT.2)
  exact bracket ha hb hx hy sub ⟨lt, tr⟩ mesh (sample l hl) (sample r hr)

/-- An endpoint bound from finite, noisy data. Neither switch time needs to
be a sample. The separation of the two proposed switch times enters only
in the final conversion from a total history to a free level. -/
theorem sampled_ambiguity {a b T noise gap : ℝ} {X Y : ℝ → State}
    (ha : a ∈ Icc (0 : ℝ) 100) (hb : b ∈ Icc (0 : ℝ) 100)
    (hx : ResourceBounds a X) (hy : ResourceBounds b Y)
    (hT : T ∈ Icc (0 : ℝ) 100) (hn : 0 ≤ noise) (data : SharedRecord X Y T noise gap) :
    let ε := 2 * noise + 9/4 * gap ^ 2
    |X T 1 - Y T 1| ≤ √(26*ε) + (7/2 + 55 * |b-a|)*ε :=
  ambiguity ha hb hx hy hT (by positivity) (shared_history ha hb hx hy hT data)

/-- At the initial time, one exact reading suffices for the limiting case. -/
theorem single_initial_reading {a b : ℝ} {X Y : ℝ → State}
    (ha : a ∈ Icc (0 : ℝ) 100) (hb : b ∈ Icc (0 : ℝ) 100)
    (hx : ResourceBounds a X) (hy : ResourceBounds b Y) : X 0 1 = Y 0 1 := by
  have data : SharedRecord X Y 0 0 0 := by
    refine ⟨{0}, fun _ => 0, ?_, ?_⟩
    · simp [total, hx.run.start, hy.run.start]
    · intro t ht
      have : t = 0 := le_antisymm ht.2 ht.1
      subst t
      exact ⟨0, by simp, 0, by simp, by simp⟩
  have result := sampled_ambiguity ha hb hx hy (by norm_num) (by norm_num) data
  simpa [sub_eq_zero] using result

/-- A pair of independently measured records. At the common sample
times their measured discrepancy is at most w, and each reading has
absolute error at most η in the same units. -/
structure Paired (X Y : ℝ → State) (s T w η g : ℝ) : Prop where
  observed : ∃ S : Finset ℝ, ∃ m n : ℝ → ℝ,
    (∀ t ∈ S, |total X t - m t| ≤ η ∧ |total Y t - n t| ≤ η ∧ |m t - n t| ≤ w) ∧
    ∀ t ∈ Icc s T, ∃ l ∈ S, ∃ r ∈ S, s ≤ l ∧ l ≤ t ∧ t ≤ r ∧ r ≤ T ∧ r-l ≤ g

/-- After both switches, the effect of unknown initial occupancy
diminishes. No common startup history needs to be measured. -/
theorem loaded_pair {a b s T w η g : ℝ} {X Y : ℝ → State}
    (ha : a ∈ Icc (0 : ℝ) 100) (hb : b ∈ Icc (0 : ℝ) 100)
    (hx : ResourceBounds a X) (hy : ResourceBounds b Y)
    (hs : a ≤ s) (ht : b ≤ s) (stop : T ≤ 100)
    (hw : 0 ≤ w) (hn : 0 ≤ η) (samples : Paired X Y s T w η g) :
    ∀ t ∈ Icc s T, |X t 1 - Y t 1| ≤
      13/8*(w + 2*η + 9/4*g^2) + 3/2 * exp (-(17/10)*(t-s)) := by
  intro t hmem
  let ε := w + 2*η + 9/4*g^2
  have he : 0 ≤ ε := by unfold ε; positivity
  have sub : Icc s T ⊆ Icc (0 : ℝ) 100 := Icc_subset_Icc (ha.1.trans hs) stop
  have close : ∀ u ∈ Icc s T, |total X u - total Y u| ≤ ε := by
    obtain ⟨S, m, n, data, cover⟩ := samples.observed
    have read (u : ℝ) (hu : u ∈ S) : |total X u - total Y u| ≤ w + 2*η := by
      obtain ⟨ex, ey, gap⟩ := data u hu
      obtain ⟨xl, xu⟩ := abs_le.mp ex
      obtain ⟨yl, yu⟩ := abs_le.mp ey
      obtain ⟨gl, gu⟩ := abs_le.mp gap
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    intro u hu
    obtain ⟨l, hl, r, hr, sl, lu, ur, rt, mesh⟩ := cover u hu
    exact bracket ha hb hx hy ((Icc_subset_Icc sl rt).trans sub)
      ⟨lu, ur⟩ mesh (read l hl) (read r hr)
  have ss := sub (left_mem_Icc.mpr (hmem.1.trans hmem.2))
  have init : |X s 4 - Y s 4| ≤ 5/8*ε + 3/2 :=
    abs_le.mpr ⟨by linarith [hx.nonnegative s ss 4, (hy.material s ss).2.1],
      by linarith [hy.nonnegative s ss 4, (hx.material s ss).2.1]⟩
  have cmp := occupancy_error (loaded_binding hx hs stop) (loaded_binding hy ht stop)
    (r := 17/10) (by norm_num) (by norm_num) init (by
      intro u hu
      unfold total
      linarith [(hx.material u (sub hu)).2.1, hy.nonnegative u (sub hu) 1]) (by
      intro u hu
      have low := hx.nonnegative u (sub hu) 4
      have room : 0 ≤ 2 - X u 4 := by linarith [(hx.material u (sub hu)).2.1]
      rw [sub_self, mul_zero, add_zero, one_mul, abs_mul, abs_of_nonneg room, one_mul]
      refine (mul_le_mul_of_nonneg_left (close u hu) room).trans ?_
      unfold total
      linarith only [mul_nonneg low he, mul_nonneg (hy.nonnegative u (sub hu) 1) he])
    t hmem
  obtain ⟨cl, cu⟩ := abs_le.mp cmp
  obtain ⟨ql, qu⟩ := abs_le.mp (close t hmem)
  unfold total at ql qu
  change _ ≤ 13/8*ε + _
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Within 0.06 after three shared loaded time units, with explicit
allowances for two independent readings and nonuniform sample gaps. -/
theorem loaded_transfer {a b s T : ℝ} {X Y : ℝ → State}
    (ha : a ∈ Icc (0 : ℝ) 100) (hb : b ∈ Icc (0 : ℝ) 100)
    (hx : ResourceBounds a X) (hy : ResourceBounds b Y)
    (hs : a ≤ s) (ht : b ≤ s) (stop : T ≤ 100)
    (samples : Paired X Y s T (1/250) (1/500) (1/10)) :
    ∀ t ∈ Icc (s+3) T, |X t 1 - Y t 1| ≤ 3/50 := by
  intro t hmem
  apply (loaded_pair ha hb hx hy hs ht stop (by norm_num) (by norm_num) samples t
    ⟨by linarith [hmem.1], hmem.2⟩).trans
  have large : 145 ≤ exp (17/10*(t-s)) := by
    calc
      (145 : ℝ) ≤ (2.71:ℝ)^5 := by norm_num
      _ ≤ exp 1 ^ 5 := pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) _
      _ = exp ((5:ℕ) * (1:ℝ)) := (exp_nat_mul _ _).symm
      _ ≤ exp (17/10*(t-s)) := exp_le_exp.mpr (by norm_num; linarith [hmem.1])
  rw [neg_mul, exp_neg, ← div_eq_mul_inv]
  have rest : 3/2 / exp (17/10*(t-s)) ≤ (3/2)/145 :=
    (div_le_iff₀ (exp_pos _)).mpr (by linarith)
  linarith

end Readout
