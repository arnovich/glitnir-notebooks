import OneBitLimits.Decision
import OneBitLimits.Window

/-! # Time and noise limits for every admissible instance -/

namespace OneBitLimits.Trial
open MissingBit Set
noncomputable section

variable {p : Plant} {x₀ : State} {α τ T δ s u : ℝ} (P : Trial p x₀ α τ T)
  {choose : ℝ → Bool}

theorem enzyme (b i : Bool) : ∀ t ∈ horizon, P.x b i t 2 ≤ 20 / 11 := by
  apply ((P.sol b i).toIntegralSolution.coord 2).le_const
  · intro t ht he
    change P.v i t - (p.decay + growth p (P.x b i t)) * P.x b i t 2 ≤ 0
    have hg := (growth_bounds p (P.physical b i t ht)).1
    have hp := mul_le_mul_of_nonneg_right
      (show 198 / 25 ≤ p.decay + growth p (P.x b i t) by linarith [p.hdecay.1])
      (P.physical b i t ht 2).1
    linarith [(P.sched i |>.2 t ht).2]
  · rw [(P.sol b i).toIntegralSolution.start]
    linarith [P.init.e.2]

theorem supply (b i : Bool) (t : ℝ) (ht : t ∈ horizon) :
    p.a * P.x b i t 2 ≤ 46 / 25 := by
  have ha := mul_le_mul p.ha.2 (P.enzyme b i t ht) (P.physical b i t ht 2).1 (by norm_num)
  linarith

theorem upper (b i : Bool) : ∀ t ∈ horizon, P.x b i t 3 ≤ 93 / 50 := by
  apply ((P.sol b i).toIntegralSolution.coord 3).le_const
  · intro t ht hm
    change p.a * P.x b i t 2 - (p.b + growth p (P.x b i t)) * P.x b i t 3 -
      removal p (load α τ b t) (P.x b i t 3) ≤ 0
    have hg := (growth_bounds p (P.physical b i t ht)).1
    have hpos := (P.physical b i t ht 3).1
    have hp := mul_le_mul_of_nonneg_right
      (show 99 / 100 ≤ p.b + growth p (P.x b i t) by linarith [p.hb.1]) hpos
    linarith [P.supply b i t ht, (removal_bounds p ((demand_load P.amp τ b).2 t ht) hpos).1]
  · rw [(P.sol b i).toIntegralSolution.start]
    linarith [P.init.m.2]

/-- At the switch the gap vanishes. It can only grow at a limited rate after it. -/
theorem opening (ht : τ ≤ T) :
    P.gap ≤ 9393 / 10000 * (1 - Real.exp (-2 * (T - τ))) := by
  have hτ : τ ∈ horizon := ⟨by linarith [P.arrival.1], by linarith [P.arrival.2]⟩
  have cmp := gap_exp_compare (A := -(9393 / 5000)) (B := 2)
    ((P.balance false).mul (-1)) hτ P.time ht (by norm_num) (by
      intro t h
      have ht' : t ∈ horizon := ⟨hτ.1.trans h.1.le, h.2.le.trans P.time.2⟩
      rw [P.rate_eq false ht']
      have hg := (growth_bounds p (P.physical true false t ht')).1
      have hrem := (removal_bounds p ((demand_load P.amp τ true).2 t ht')
        (P.physical true false t ht' 3).1).2
      have hout : P.x true false t 3 + P.D false t ≤ 93 / 50 := by
        unfold D
        linarith [P.upper false false t ht']
      have tilt := mul_le_mul_of_nonneg_right
        (show 99 / 100 ≤ p.b + growth p (P.x true false t) by linarith [p.hb.1])
        (P.ordered false t ht')
      linarith)
  rw [P.zero_at hτ le_rfl] at cmp
  have hdiv := (le_div_iff₀ (Real.exp_pos _)).mpr cmp
  rw [neg_mul, Real.exp_neg]
  change P.D false T ≤ _
  simp only [div_eq_mul_inv] at hdiv
  linarith

/-- A common prefix keeps both trajectories in the tracking band only briefly. -/
theorem latest_window (hs : s ∈ Icc (3 : ℝ) 4) (hu : 7 ≤ u) (hδ : 0 ≤ δ)
    (h : P.Robust δ choose s u) : T < s + 8331 / 10000 := by
  by_contra! hlate
  let L := s + 8331 / 10000
  have hL : L ∈ Icc s 25 := ⟨by unfold L; linarith, by unfold L; linarith [hs.2]⟩
  have tracks : ∀ b, Band (P.x b false) s L := by
    intro b t ht
    have ht' : t ≤ s + 8331 / 10000 := ht.2
    exact P.prefix_band hδ h b ⟨ht.1, by linarith [hs.2]⟩
      ⟨by linarith [ht.1, hs.1], ht'.trans hlate⟩
  exact lt_irrefl L (common_window_bound P.init P.amp P.arrival (P.sched false)
    (P.sol false false) (P.sol true false) hs hL (tracks false) (tracks true))

/-- The gap has to exceed twice the radius. Its upper limit grows with delay. -/
theorem tradeoff (hs : s ∈ Icc (3 : ℝ) 4) (hu : 7 ≤ u) (hδ : 0 ≤ δ)
    (h : P.Robust δ choose s u) :
    τ < T ∧ T < s + 8331 / 10000 ∧
    2 * δ < 9393 / 10000 * (1 - Real.exp (-2 * (T - τ))) ∧ (s ≤ T → δ < 1 / 5) := by
  have ht := P.after_switch hs.2 hu hδ h
  have hl := P.latest_window hs hu hδ h
  have sep := P.separated hs.2 hu h
  refine ⟨ht, hl, sep.trans_le (P.opening ht.le), fun hst => ?_⟩
  linarith [P.in_band hδ h ⟨hst, by linarith [hs.2]⟩]

/-- The selected no-load trajectory cannot fall arbitrarily fast before s. -/
theorem falling (hδ : 0 ≤ δ) (h : P.Robust δ choose s u)
    (hs : s ∈ Icc (3 : ℝ) 4) (hu : 7 ≤ u) (ht : T ≤ s) :
    P.reading false ≤ 6 / 5 * Real.exp (531 / 500 * (s - T)) := by
  let i := choose (P.reading false + 0)
  have st : s ∈ horizon := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hgoal : P.x false i s 3 ≤ 6 / 5 :=
    (h false 0 (by simpa using hδ) s ⟨le_rfl, by linarith [hs.2]⟩).2
  have cmp := gap_exp_compare (A := 0) (B := 531 / 500)
    ((P.sol false i).toIntegralSolution.coord 3) P.time st ht (by norm_num) (by
      intro t ht'
      have m : t ∈ horizon := ⟨P.time.1.trans ht'.1.le, ht'.2.le.trans st.2⟩
      have py := P.physical false i t m
      have hg := (growth_bounds p py).2
      have tilt := mul_le_mul_of_nonneg_right
        (show p.b + growth p (P.x false i t) ≤ 531 / 500 by linarith [p.hb.2]) (py 3).1
      change _ ≤ p.a * P.x false i t 2 - (p.b + growth p (P.x false i t)) * P.x false i t 3 -
        removal p 0 (P.x false i t 3)
      simp only [removal, zero_mul, zero_div]
      linarith [mul_nonneg (by linarith [p.ha.1] : 0 ≤ p.a) (py 2).1])
  rw [P.observation false i] at cmp
  linarith [mul_le_mul_of_nonneg_right hgoal (Real.exp_pos (531 / 500 * (s - T))).le]

/-- The selected loaded trajectory cannot recover arbitrarily fast before s. -/
theorem rising (hδ : 0 ≤ δ) (h : P.Robust δ choose s u)
    (hs : s ∈ Icc (3 : ℝ) 4) (hu : 7 ≤ u) (ht : T ≤ s) :
    46 / 45 - 2 / 9 * Real.exp (9 / 5 * (s - T)) ≤ P.reading true := by
  let i := choose (P.reading true + 0)
  have st : s ∈ horizon := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hgoal : 4 / 5 ≤ P.x true i s 3 :=
    (h true 0 (by simpa using hδ) s ⟨le_rfl, by linarith [hs.2]⟩).1
  have cmp := gap_exp_compare (A := -(46 / 25)) (B := 9 / 5)
    (((P.sol true i).toIntegralSolution.coord 3).mul (-1)) P.time st ht (by norm_num) (by
      intro t ht'
      have m : t ∈ horizon := ⟨P.time.1.trans ht'.1.le, ht'.2.le.trans st.2⟩
      have active : load α τ true t = α := by
        simp [load, ((P.after_switch hs.2 hu hδ h).trans ht'.1).le]
      have py := P.physical true i t m
      have hm := (py 3).1
      have hm' : P.x true i t 3 ≤ 3 := (py 3).2
      have hg := (growth_bounds p py).1
      have tilt := mul_le_mul_of_nonneg_right
        (show 99 / 100 ≤ p.b + growth p (P.x true i t) by linarith [p.hb.1]) hm
      have loss : 81 / 100 * P.x true i t 3 ≤ removal p α (P.x true i t 3) := by
        apply (le_div_iff₀ (add_pos_of_pos_of_nonneg one_pos (mul_nonneg p.hk.1 hm))).mpr
        have denom : 1 + p.k * P.x true i t 3 ≤ 23 / 20 := by
          linarith [mul_le_mul_of_nonneg_right p.hk.2 hm]
        linarith [mul_le_mul_of_nonneg_left denom hm, mul_le_mul_of_nonneg_right P.amp.1 hm]
      change _ ≤ -1 * (p.a * P.x true i t 2 - (p.b + growth p (P.x true i t)) * P.x true i t 3 -
        removal p (load α τ true t) (P.x true i t 3))
      rw [active]
      linarith [P.supply true i t m])
  rw [P.observation true i] at cmp
  linarith [mul_le_mul_of_nonneg_right hgoal (Real.exp_pos (9 / 5 * (s - T))).le]

/-- A necessary upper bound on the error that tightens near the tracking deadline. -/
theorem closing (hs : s ∈ Icc (3 : ℝ) 4) (hu : 7 ≤ u) (hδ : 0 ≤ δ)
    (h : P.Robust δ choose s u) (ht : T ≤ s) :
    2 * δ < 6 / 5 * Real.exp (531 / 500 * (s - T)) -
      46 / 45 + 2 / 9 * Real.exp (9 / 5 * (s - T)) := by
  have sep := P.separated hs.2 hu h
  unfold gap at sep
  linarith [P.rising hδ h hs hu ht, P.falling hδ h hs hu ht]

end
end OneBitLimits.Trial
