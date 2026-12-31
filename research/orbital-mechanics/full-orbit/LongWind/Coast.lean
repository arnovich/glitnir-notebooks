import LongWind.Intervals

/-! A five-leg program can be frozen at time S and then observed at any
later T. Coast contributes zero to the circular-clock moment. The error
estimate still uses all of the elapsed time. -/

noncomputable section
namespace LongWind
open OrbitLoss Set Real

def coast (S : ℝ) (q : ℝ → ℝ) (t : ℝ) := q (min t S)

variable {T S F m n a b c d : ℝ} {q θ r p : ℝ → ℝ}

lemma coast_cap (hw : S ∈ Icc 0 T) (hf : 0 ≤ F) (e : Capped S F id q) :
    Capped T F id (coast S q) := by
  refine ⟨by simp [coast,min_eq_left hw.1,e.start],?_⟩
  intro s t hs hst _
  have h := e.change (le_min hs hw.1) (min_le_min hst le_rfl) (min_le_right t S)
  refine ⟨h.1,h.2.trans (mul_le_mul_of_nonneg_left ?_ hf)⟩
  simp only [id_eq]
  rcases le_total s S with hv|hv
  · rw [min_eq_left hv]
    exact sub_le_sub (min_le_left _ _) le_rfl
  rw [min_eq_right hv,min_eq_right (hv.trans hst)]
  linarith

lemma coast_cost (hw : S ∈ Icc 0 T) (d : Law T (coast S q))
    (z : Newton T θ (coast S q) r p) :
    Bill 0 (q S) (coast S q) r p S T 0 := by
  have h : UniformLeg (coast S q) S T 0 := by
    intro t ht
    exact (hasDerivAt_const t (q S)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (lt_mem_nhds ht.1) (fun _ hs => by
        rw [coast,min_eq_right (le_of_lt hs)]))
  have he : coast S q T = q S := by rw [coast,min_eq_right hw.2]
  simpa only [he,zero_mul] using h.bill 0 d z hw.1 le_rfl hw.2

theorem Times.followed (h : Times S a b c d) (hw : S ∈ Icc 0 T)
    (e : Law T (coast S (program m n a b c d)))
    (z : Newton T θ (coast S (program m n a b c d)) r p) :
    |score 0 (coast S (program m n a b c d)) r p T -
      (m*sin S + (n-m)*harmonic a b c d)| ≤ 4*(program m n a b c d S)^2*T := by
  let q := program m n a b c d
  have he : EqOn (coast S q) q (Icc 0 S) := by
    intro t ht
    rw [coast,min_eq_left ht.2]
  have hc := e.restrict hw
  have hz : q 0 = 0 := (he (left_mem_Icc.mpr hw.1)).symm.trans e.start
  have hm : Law S q :=
    ⟨hc.cont.congr he.symm,hz,fun s hs t ht k => by rw [← he hs,← he ht]; exact hc.mono hs ht k,
      by rw [← he (right_mem_Icc.mpr hw.1)]; exact hc.finish⟩
  have y := z.restrict hw.2
  have n₀ : Newton S θ q r p :=
    ⟨y.turn,y.cr,y.cp,y.positive,y.r0,y.p0,y.dr,
      fun t ht => by rw [← he (Ioo_subset_Icc_self ht)]; exact y.dp t ht⟩
  have hi := h.cost 0 hm n₀
  have hl := coast_cost hw e z
  have hh : score 0 (coast S q) r p S = score 0 q r p S := by
    simp [score,coast]
  simp only [Bill,sub_zero,sin_zero] at hi hl
  have h₀ : score 0 q r p 0 = 0 := by simp [score,z.r0,z.p0,hz]
  change |score 0 (coast S q) r p T - score 0 (coast S q) r p S| ≤ 4*(q S)^2*(T-S) at hl
  rw [hh] at hl
  change |score 0 q r p S - score 0 q r p 0 - (m*sin S+(n-m)*harmonic a b c d)| ≤
    4*(q S)^2*S at hi
  rw [h₀] at hi
  change |score 0 (coast S q) r p T - (m*sin S+(n-m)*harmonic a b c d)| ≤ 4*(q S)^2*T
  rw [abs_le]
  constructor <;> linarith [(abs_le.mp hl).1,(abs_le.mp hl).2,(abs_le.mp hi).1,(abs_le.mp hi).2]

end LongWind
