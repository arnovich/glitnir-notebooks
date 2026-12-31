import Population.Signal

/-! # What one mean can guarantee

The unloaded comparison has the same initialization and parameters.
Its switch can be placed at T because no occupancy has yet accumulated.
The inequality applies pointwise before averaging.
-/

namespace Population
open SAIF Sampling Set
noncomputable section

def base (T : ℝ) := free T T

theorem unloaded {T : ℝ} (ht : T ∈ Icc (0 : ℝ) 100) (β : ℝ) :
    report β T T = base T := by
  have box := (path_valid ht).before T (right_mem_Icc.mpr ht.1) 4
  have zero : occupied T T = 0 := le_antisymm box.2 box.1
  simp [report, zero, base]

variable {l T a k : ℝ}

theorem pointwise (w : Window l T) (ha : a ∈ Icc l T) (kn : 0 ≤ k)
    (ref : base T ∈ Icc (9/5 : ℝ) (11/5)) :
    cost k (base T-9/5) * (1-tracking T a) ≤ report (1+k) T a - base T := by
  have endpt := right_mem_Icc.mpr (ha.1.trans ha.2)
  have bound := (w.compare ha endpt ha.2 kn).1
  rw [unloaded (w.sub endpt)] at bound
  have cap := (w.strict.monotoneOn ha endpt ha.2).trans ref.2
  by_cases low : 9/5 ≤ free T a
  · have inside : free T a ∈ Icc (9/5 : ℝ) (11/5) := ⟨low, cap⟩
    simp only [tracking, inBand, inside, ↓reduceIte, sub_self, mul_zero]
    exact le_trans (show 0 ≤ cost k (free T T-free T a) by
      have pos := sub_nonneg.mpr (w.strict.monotoneOn ha endpt ha.2)
      unfold cost
      positivity) bound
  have out : free T a ∉ Icc (9/5 : ℝ) (11/5) := fun h => low h.1
  simp only [tracking, inBand, out, ↓reduceIte, sub_zero, mul_one]
  exact (cost_mono kn (sub_nonneg.mpr ref.1)
    (sub_le_sub_left (le_of_not_ge low) (base T))).trans bound

/-- A bulk reading bounds the out-of-band fraction, without a
clearance assumption, variance data or an observation of each unit. -/
theorem from_mean (w : Window l T) {p : Mix} (off : p.Supported (Icc l T)) (kn : 0 ≤ k)
    (ref : base T ∈ Icc (9/5 : ℝ) (11/5)) :
    cost k (base T-9/5) * (1-p.mean (tracking T)) ≤ p.mean (report (1+k) T) - base T := by
  have cmp := p.mono (f := fun a => cost k (base T-9/5) * (1-tracking T a))
    (g := fun a => report (1+k) T a - base T)
    fun i => pointwise w (off i) kn ref
  have diff : p.mean (fun t => 1-tracking T t) = 1-p.mean (tracking T) := by
    simpa only [neg_one_mul, sub_eq_neg_add] using p.affine (-1) 1 (tracking T)
  have signal : p.mean (fun a => report (1+k) T a - base T) =
      p.mean (report (1+k) T) - base T := by
    simpa only [one_mul, sub_eq_add_neg] using p.affine 1 (-base T) (report (1+k) T)
  rwa [p.scale, diff, signal] at cmp

/-- F is the unloaded reading, S is the population reading. Each
absolute error is at most 0.0002 in the common free-response scale. -/
theorem mean_test (w : Window l T) {p : Mix} (off : p.Supported (Icc l T))
    (contrast : 1/2 ≤ k) {F S : ℝ}
    (er : |F-base T| ≤ 1/5000) (es : |S-p.mean (report (1+k) T)| ≤ 1/5000)
    (range : F ∈ Icc (183/100 : ℝ) (219/100)) (gap : S-F ≤ 1/1000) :
    9/10 ≤ p.mean (tracking T) := by
  have ref : base T ∈ Icc (9/5 : ℝ) (11/5) :=
    ⟨by linarith only [range.1, (abs_le.mp er).2], by linarith only [range.2, (abs_le.mp er).1]⟩
  have bound := from_mean w off (by linarith only [contrast] : 0 ≤ k) ref
  have low : 149/10000 ≤ cost k (base T-9/5) := by
    unfold cost
    have product := mul_le_mul contrast
      (show 149/5000 ≤ base T-9/5 by linarith only [range.1, (abs_le.mp er).2])
      (by norm_num) (by linarith only [contrast])
    linarith only [product, sq_nonneg (base T-9/5)]
  by_contra! bad
  linarith only [bound, (abs_le.mp er).2, (abs_le.mp es).1, gap,
    mul_le_mul low (show 1/10 ≤ 1-p.mean (tracking T) by linarith only [bad])
      (by norm_num) (by linarith only [low])]

/-- At the constructed T the test tolerates a genuinely mixed
population with an early group outside the band, under all allowed
errors and all responses from 1.50 through 1.51. -/
theorem mean_test_attained {c : ℝ} (w : Crossing l c T) :
    ∃ p : Mix, Empirical 250 p ∧ p.Supported (Icc l T) ∧ p.mean (tracking T) = 249/250 ∧
      ∀ k ∈ Icc (1/2 : ℝ) (51/100), ∀ F S : ℝ,
        |F-base T| ≤ 1/5000 → |S-p.mean (report (1+k) T)| ≤ 1/5000 →
        F ∈ Icc (183/100 : ℝ) (219/100) ∧ S-F ≤ 1/1000 := by
  let p := grouped l T 1 249 (by decide)
  have lt := (w.left.trans w.right).le
  have ha := left_mem_Icc.mpr lt
  have ht := right_mem_Icc.mpr lt
  have r := w.pair ha ht lt
  refine ⟨p, grouped_equal _ _ _ _ _, ?_, ?_, ?_⟩
  · intro i
    exact (grouped_times l T 1 249 (by decide) i).elim
      (fun h => h.symm ▸ ha) (fun h => h.symm ▸ ht)
  · have outside : free T l ∉ Icc (9/5 : ℝ) (11/5) :=
      fun h => by linarith only [h.1,w.first]
    have inside : free T T ∈ Icc (9/5 : ℝ) (11/5) :=
      ⟨by linarith only [w.last.1],w.last.2⟩
    unfold p
    rw [grouped_mean]
    norm_num [tracking, inBand, outside, inside]
  intro k hk F S er es
  have freeGap := (w.order w.endpt ha ht lt).1.2
  have low : 367/200 ≤ base T := w.last.1
  have high : base T ≤ 81/40 := by unfold base; linarith only [w.first, freeGap, w.width]
  have budget : report (1+k) T l - base T ≤ 3/20 := by
    have bound := (w.compare ha ht lt (show 0 ≤ k by linarith only [hk.1])).2
    rw [unloaded (w.sub ht)] at bound
    have q := (abs_le.mp (r.smallSignal w.endpt lt)).2
    have o := mul_le_mul hk.2 (r.occBound T ht) (r.cPos ht) (by norm_num)
    have eq : report (1+k) T l - base T =
        Q (path l) (path T) T + k*C (path l) (path T) T := by
      rw [← unloaded (w.sub ht) (1+k)]
      unfold report free occupied Q Readout.total C
      ring
    rw [eq]
    rw [show T-l = 1/20 by linarith only [w.width]] at o q
    linarith only [o,q]
  unfold p at es
  rw [grouped_mean, unloaded (w.sub ht)] at es
  norm_num only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, one_mul] at es
  exact ⟨⟨by linarith only [low, (abs_le.mp er).1], by linarith only [high, (abs_le.mp er).2]⟩,
    by linarith only [budget, (abs_le.mp er).1, (abs_le.mp es).2]⟩

end
end Population
