import Population.Counts

/-! # Two moments of free concentration and a known clearance

The population mean can lie strictly inside the desired band while
the true fraction in it varies from 20% to 90%. These endpoints are
sharp even with a known clearance of 0.005 from the lower threshold.
-/

namespace Population
open Set
noncomputable section

def clear (y : ℝ) : Prop := y ≤ 359/200 ∨ 361/200 ≤ y

structure FreeData (T : ℝ) (p : Mix) : Prop where
  clearance : ∀ i, clear (free T (p.time i))
  avg : p.mean (free T) = 1801/1000
  var : p.variance (free T) = (12/1000)^2

private theorem quadratic (y : ℝ) (sep : clear y) (cap : y ≤ 11/5) :
    (1/25)^2 * inBand y ≤ (y-353/200)^2 ∧
    (3/100)^2 * (1-inBand y) ≤ (y-365/200)^2 := by
  rcases sep with low | high
  · have out : y ∉ Icc (9/5 : ℝ) (11/5) := fun h => by linarith only [low, h.1]
    simp only [inBand, out, ↓reduceIte, mul_zero, sub_zero, mul_one]
    exact ⟨sq_nonneg _, by
      rw [← neg_sq (y-365/200)]
      exact pow_le_pow_left₀ (by norm_num) (by linarith only [low]) 2⟩
  have inside : y ∈ Icc (9/5 : ℝ) (11/5) := ⟨by linarith only [high], cap⟩
  simp only [inBand, inside, ↓reduceIte, mul_one, sub_self, mul_zero]
  exact ⟨pow_le_pow_left₀ (by norm_num) (by linarith only [high]) 2, sq_nonneg _⟩

theorem limits {T : ℝ} {p : Mix} (data : FreeData T p)
    (cap : ∀ i, free T (p.time i) ≤ 11/5) :
    p.mean (tracking T) ∈ Icc (1/5 : ℝ) (9/10) := by
  have hi := p.mono (f := fun t => (1/25)^2 * tracking T t)
    (g := fun t => (free T t-353/200)^2) fun i =>
      (quadratic _ (data.clearance i) (cap i)).1
  have lo := p.mono (f := fun t => (3/100)^2 * (1-tracking T t))
    (g := fun t => (free T t-365/200)^2) fun i =>
      (quadratic _ (data.clearance i) (cap i)).2
  have diff : p.mean (fun t => 1-tracking T t) = 1-p.mean (tracking T) := by
    simpa only [neg_one_mul, sub_eq_neg_add] using p.affine (-1) 1 (tracking T)
  rw [p.scale, moment_shift, data.var, data.avg] at hi
  rw [p.scale, diff, moment_shift, data.var, data.avg] at lo
  exact ⟨by linarith only [lo], by linarith only [hi]⟩

namespace Crossing
variable {l c T : ℝ} (w : Crossing l c T)
include w

private theorem attain_group {x y : ℝ} (k j : ℕ) (pos : 0 < k+j)
    (hx : x ∈ Icc (353/200 : ℝ) (359/200)) (hy : y ∈ Icc (361/200 : ℝ) (367/200))
    (avg : (k*x+j*y)/((k+j:ℕ):ℝ) = 1801/1000)
    (var : (k*(x-1801/1000)^2+j*(y-1801/1000)^2)/((k+j:ℕ):ℝ) = (12/1000)^2) :
    ∃ p : Mix, Empirical (k+j) p ∧ p.Supported (Icc l T) ∧ FreeData T p ∧
      p.mean (tracking T) = j/((k+j:ℕ):ℝ) := by
  obtain ⟨a, ha, ax⟩ := w.attainable (y := x) ⟨hx.1, by linarith only [hx.2]⟩
  obtain ⟨b, hb, by'⟩ := w.attainable (y := y) ⟨by linarith only [hy.1], hy.2⟩
  let p := grouped a b k j pos
  have time := grouped_times a b k j pos
  have mean : p.mean (free T) = 1801/1000 := by
    unfold p
    rwa [grouped_mean, ax, by']
  refine ⟨p, grouped_equal _ _ _ _ _, ?_, ⟨?_, mean, ?_⟩, ?_⟩
  · intro i
    exact (time i).elim (fun h => h.symm ▸ ha) (fun h => h.symm ▸ hb)
  · intro i
    unfold p
    rcases time i with h | h
    · rw [h, ax]; exact Or.inl hx.2
    · rw [h, by']; exact Or.inr hy.1
  · rw [Mix.variance, mean]
    unfold p
    rw [grouped_mean]
    simpa only [ax, by'] using var
  · have left : x ∉ Icc (9/5 : ℝ) (11/5) := fun h => by linarith only [h.1, hx.2]
    have right : y ∈ Icc (9/5 : ℝ) (11/5) :=
      ⟨by linarith only [hy.1], by linarith only [hy.2]⟩
    unfold p
    rw [grouped_mean]
    simp only [tracking, ax, by', inBand, left, right, ↓reduceIte, mul_zero, zero_add, mul_one]

/-- At the same T, both ends of the rigorous interval are attained
by ten equally weighted trajectories. -/
theorem exact_free_interval :
    (∀ p : Mix, p.Supported (Icc l T) → FreeData T p →
      p.mean (tracking T) ∈ Icc (1/5 : ℝ) (9/10)) ∧
    (∃ p : Mix, Empirical 10 p ∧ p.Supported (Icc l T) ∧ FreeData T p ∧
      p.mean (tracking T) = 1/5) ∧
    (∃ p : Mix, Empirical 10 p ∧ p.Supported (Icc l T) ∧ FreeData T p ∧
      p.mean (tracking T) = 9/10) := by
  refine ⟨fun _ h d => limits d (fun i => w.cap (h i)), ?_, ?_⟩
  · obtain ⟨p, eq, s, d, f⟩ := w.attain_group (x := 359/200) (y := 365/200)
      8 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    exact ⟨p, eq, s, d, by norm_num at f; linarith only [f]⟩
  obtain ⟨p, eq, s, d, f⟩ := w.attain_group (x := 353/200) (y := 361/200)
    1 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨p, eq, s, d, by norm_num at f; linarith only [f]⟩

end Crossing
end
end Population
