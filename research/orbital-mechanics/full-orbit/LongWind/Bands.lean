import LongWind.Estimate

/-! A pair of intervals has at most three units of cosine integral.
The complement of a certain pair attains four. The two ranges remain
separated after allowing for the change in angular speed. -/

noncomputable section
namespace LongWind
open OrbitLoss Set Real

def two (a b c d : ℝ) := program 0 cap a b c d

def Two (q : ℝ → ℝ) :=
  ∃ a b c d, Times duration a b c d ∧ EqOn q (two a b c d) (Icc 0 duration)

/-- Full rate on [0,π/2], [3π/2,5π/2] and [7π/2,4π]. -/
def target := program cap 0 (π/2) (3*π/2) (5*π/2) (7*π/2)

variable {a b c d : ℝ} {q θ r p : ℝ → ℝ}

lemma Times.bound (h : Times duration a b c d) : harmonic a b c d ≤ 3 := by
  by_contra! hh
  unfold harmonic at hh
  have ha : π < a := by
    by_contra! h₁
    linarith [sin_nonneg_of_nonneg_of_le_pi h.start h₁, sin_le_one b,
      sin_le_one d,neg_one_le_sin c]
  have hb : 2*π < b := by
    by_contra! h₂
    have hu := sin_nonpos_of_nonpos_of_neg_pi_le (x := b-2*π)
      (by linarith) (by linarith [h.first])
    rw [sin_sub_two_pi] at hu
    linarith [sin_le_one d,neg_one_le_sin a,neg_one_le_sin c]
  have hc : 3*π < c := by
    by_contra! h₃
    have hu := sin_nonneg_of_nonneg_of_le_pi (x := c-2*π)
      (by linarith [h.gap]) (by linarith)
    rw [sin_sub_two_pi] at hu
    linarith [sin_le_one b,sin_le_one d,neg_one_le_sin a]
  have hd : d ≤ 4*π := h.end_le
  have hu := sin_nonpos_of_nonpos_of_neg_pi_le (x := d-2*π-2*π)
    (by linarith) (by linarith [h.second])
  rw [sin_sub_two_pi,sin_sub_two_pi] at hu
  linarith [sin_le_one b,neg_one_le_sin a,neg_one_le_sin c]

lemma target_times : Times duration (π/2) (3*π/2) (5*π/2) (7*π/2) := by
  unfold duration
  constructor <;> linarith [pi_pos]

lemma target_total : target duration = loss := by
  rw [target,target_times.finish]
  unfold duration loss
  ring

lemma target_cap : Capped duration cap id target :=
  target_times.cap (right_mem_Icc.mpr cap_pos.le) (left_mem_Icc.mpr cap_pos.le)

lemma target_harmonic : harmonic (π/2) (3*π/2) (5*π/2) (7*π/2) = -4 := by
  rw [harmonic,show 7*π/2 = 3*π/2+2*π by ring,sin_add_two_pi,
    show 5*π/2 = π/2+2*π by ring,sin_add_two_pi,
    show 3*π/2 = π/2+π by ring,sin_add_pi,sin_pi_div_two]
  norm_num

theorem target_band (n : Newton duration θ target r p) :
    1 - loss + 19/50000 < (r duration)⁻¹ := by
  have h := of_cap cap_pos.le target_cap (target_total.trans_le (by linarith [loss_small]))
  have hi := estimate target_times h target_total n
  rw [target_harmonic] at hi
  unfold cap at hi
  linarith [(abs_lt.mp hi).1]

lemma Times.two_cap (h : Times duration a b c d) : Capped duration LongWind.cap id (two a b c d) :=
  h.cap (left_mem_Icc.mpr cap_pos.le) (right_mem_Icc.mpr cap_pos.le)

lemma Two.cap_bound (u : Two q) : Capped duration cap id q := by
  obtain ⟨a,b,c,d,h,e⟩ := u
  refine ⟨(e (left_mem_Icc.mpr duration_pos.le)).trans h.two_cap.start,?_⟩
  intro s t hs hst ht
  rw [e ⟨hs,hst.trans ht⟩,e ⟨hs.trans hst,ht⟩]
  exact h.two_cap.change hs hst ht

theorem two_band (u : Two q) (e : q duration = loss) (n : Newton duration θ q r p) :
    (r duration)⁻¹ < 1 - loss + 16/50000 := by
  obtain ⟨a,b,c,d,h,k⟩ := u
  have m : Newton duration θ (two a b c d) r p :=
    ⟨n.turn,n.cr,n.cp,n.positive,n.r0,n.p0,n.dr,
      fun t ht => by rw [← k (Ioo_subset_Icc_self ht)]; exact n.dp t ht⟩
  have he := (k (right_mem_Icc.mpr duration_pos.le)).symm.trans e
  have w := of_cap cap_pos.le h.two_cap (he.trans_le (by linarith [loss_small]))
  have hu := (abs_lt.mp (estimate h w he m)).2
  unfold cap at hu
  linarith [h.bound]

end LongWind
