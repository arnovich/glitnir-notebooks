import FullOrbit

/-! Equivalence with ordered intervals, including touching and empty
intervals. The competitor's history matters only up to the deadline. -/
noncomputable section
namespace FullOrbit
open Set Real Wind OrbitLoss LongWind

variable {T F Q : ℝ} {q θ r p : ℝ → ℝ}

/-- From four arbitrary switch times to a wait, a loss and an idle capacity. -/
theorem parameters_of_intervals (hf : 0 < F) (k : Pulses T F q) (e : q T = Q) :
    ∃ z ∈ parameters T F Q, EqOn q (pulse F Q z) (Icc 0 T) := by
  obtain ⟨u,v,w,s,h,he⟩ := k
  have hu : u ∈ Icc 0 T := ⟨h.start,h.first.trans (h.gap.trans (h.second.trans h.end_le))⟩
  have ht := hu.1.trans hu.2
  have total : Q = F*(v-u+(s-w)) := by
    rw [← e,he (right_mem_Icc.mpr ht),h.finish,zero_mul,zero_add]
  let a := F*(v-u)
  let b := F*(w-v)
  have ha : a ∈ Icc 0 Q := by
    refine ⟨mul_nonneg hf.le (sub_nonneg.mpr h.first),?_⟩
    rw [total]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sub_nonneg.mpr h.second)) hf.le
  have hb : b ∈ Icc 0 (F*(T-u)-Q) := by
    refine ⟨mul_nonneg hf.le (sub_nonneg.mpr h.gap),?_⟩
    rw [total,← mul_sub]
    exact mul_le_mul_of_nonneg_left (by linarith [h.end_le]) hf.le
  have first : u+a/F = v := by unfold a; field_simp; ring
  have middle : u+(a+b)/F = w := by unfold a b; field_simp; ring
  have last : u+(Q+b)/F = s := by rw [total]; unfold b; field_simp; ring
  refine ⟨(u,a,b),⟨hu,ha,hb⟩,?_⟩
  intro t ht'
  rw [he ht',← first,← middle,← last,program,zero_mul,zero_add,active,
    mul_add,mul_sub,mul_sub,shifted hf ha.1,shifted hf (add_nonneg ha.1 hb.1),
    shifted hf (add_nonneg (ha.1.trans ha.2) hb.1),activation ha hb.1]
  rfl

/-- Exact matching and uniqueness stated directly for arbitrary ordered intervals. -/
theorem unique_pair (ht : T ∈ Icc 0 (2*π)) (hf : 0 < F)
    (hq : Q ∈ Ico 0 1) (hc : Q ≤ F*T) (d : Capped T F id q) (e : q T = Q)
    (n : Newton T θ q r p) :
    ∃ f, Pulses T F f ∧ f T = Q ∧
      (∃ angle R P, Newton T angle f R P ∧ R T = r T ∧ P T = p T ∧ angle T = θ T) ∧
      ∀ g, Pulses T F g → g T = Q → ∀ other S U, Newton T other g S U →
        S T = r T → U T = p T → other T = θ T → EqOn g f (Icc 0 T) := by
  obtain ⟨z,hz,_,et,m,h⟩ := compress ht hf hq hc d e n
  exact ⟨pulse F Q z,(delayed_intervals hf hz.1 hz.2.1 hz.2.2).1,et,m,by
    intro g hg eg φ R P a er ep ea
    obtain ⟨w,hw,eq⟩ := parameters_of_intervals hf hg eg
    exact eq.trans (h w hw φ R P (Global.congr_newton a eq) er ep ea)⟩

/-- No additional restrictions on the placement of the two intervals. -/
theorem intervals_iff (hf : 0 < F) :
    Pulses T F q ∧ q T = Q ↔ ∃ z ∈ parameters T F Q, EqOn q (pulse F Q z) (Icc 0 T) := by
  constructor
  · exact fun h => parameters_of_intervals hf h.1 h.2
  rintro ⟨z,hz,h⟩
  obtain ⟨⟨a,b,c,d,r,u⟩,e⟩ := delayed_intervals hf hz.1 hz.2.1 hz.2.2
  have ht := hz.1.1.trans hz.1.2
  exact ⟨⟨a,b,c,d,r,h.trans u⟩,(h (right_mem_Icc.mpr ht)).trans e⟩

/-- All the displayed caps leave strictly positive stellar mass. -/
theorem loss_lt_one (ht : 2*π < T) (hf : F ∈ Ioc 0 (allowance T)) : 2*π*F < 1 := by
  rcases le_or_gt T (4*π) with he|he
  · have w := near ht he hf
    have hh : excess T ≤ 2 := by linarith [w.half,pi_lt_d2]
    have h₁ : F ≤ 1/100 := by linarith [pow_le_pow_left₀ w.positive.le hh 3,w.small]
    linarith [mul_le_mul pi_lt_d2.le h₁ w.rate.le (by norm_num)]
  have w := far he hf
  linarith [mul_lt_mul_of_pos_right ht w.rate,w.small]

end FullOrbit
