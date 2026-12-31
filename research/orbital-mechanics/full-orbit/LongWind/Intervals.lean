import LongWind.Obstruction

/-! A pair of active intervals can start and stop anywhere in [0,T].
The total length is recovered from the observed loss. -/

noncomputable section
namespace LongWind
open OrbitLoss Set Real

def Pulses (T F : ℝ) (q : ℝ → ℝ) :=
  ∃ a b c d, Times T a b c d ∧ EqOn q (program 0 F a b c d) (Icc 0 T)

def budget (F : ℝ) := 2*π*F

variable {T F : ℝ} {q θ r p : ℝ → ℝ}

lemma Pulses.bound (k : Pulses T F q) (ht : 0 ≤ T) (hf : 0 ≤ F) : Capped T F id q := by
  obtain ⟨a,b,c,d,h,e⟩ := k
  have hh := h.cap (left_mem_Icc.mpr hf) (right_mem_Icc.mpr hf)
  refine ⟨(e (left_mem_Icc.mpr ht)).trans hh.start,?_⟩
  intro s t hs hst ht
  rw [e ⟨hs,hst.trans ht⟩,e ⟨hs.trans hst,ht⟩]
  exact hh.change hs hst ht

lemma Pulses.realized (k : Pulses T F q) (ht : 0 ≤ T) (hf : 0 ≤ F)
    (e : q T = budget F) (hb : budget F ≤ 1) : ∃ θ r p, Newton T θ q r p :=
  exists_motion ht (of_cap hf (k.bound ht hf) (e.trans_le hb))

lemma Pulses.cost (k : Pulses T F q) (ht : 0 ≤ T) (hf : 0 < F)
    (e : q T = budget F) (hb : budget F ≤ 1) (z : Newton T θ q r p) (β : ℝ) :
    ∃ a b c d, Times T a b c d ∧ b-a+(d-c) = 2*π ∧
      |score β q r p T - F*harmonic (a-β) (b-β) (c-β) (d-β)| ≤ 4*(budget F)^2*T := by
  obtain ⟨a,b,c,d,t,h⟩ := k
  have n : Newton T θ (program 0 F a b c d) r p :=
    ⟨z.turn,z.cr,z.cp,z.positive,z.r0,z.p0,z.dr,
      fun u hu => by rw [← h (Ioo_subset_Icc_self hu)]; exact z.dp u hu⟩
  have he := (h (right_mem_Icc.mpr ht)).symm.trans e
  have hh := t.cap (left_mem_Icc.mpr hf.le) (right_mem_Icc.mpr hf.le)
  have hc := t.cost β (of_cap hf.le hh (he.trans_le hb)) n
  refine ⟨a,b,c,d,t,?_,?_⟩
  · rw [t.finish,budget] at he
    apply mul_right_cancel₀ hf.ne'
    linarith
  unfold Bill at hc
  simpa [score,z.r0,z.p0,hh.start,e,he] using hc

end LongWind
