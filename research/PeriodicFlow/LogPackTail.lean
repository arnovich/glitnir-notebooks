import PeriodicFlow.FormationWeight
import PeriodicFlow.LogPackStock

/-! High inputs feeding a low output come in pairs. Charge their work
directly to the palinstrophy, keeping coefficient one on observed
input. -/
namespace PeriodicFlow
open Set
open scoped InnerProductSpace

theorem pack_grid_subset {K H : ℝ} (kh : K ≤ H) :
    (log_finite K).toFinset ⊆ (log_finite H).toFinset := by
  intro k hk
  exact (log_finite H).mem_toFinset.mpr
    ((show frequency k ≤ K from (log_finite K).mem_toFinset.mp hk).trans kh)

private theorem pair_gap {k q : RefGrid} {K : ℝ}
    (small : frequency k ≤ K) (large : 2*K ≤ frequency q) :
    K ≤ frequency (k-q) := by
  have neg : refVector (-(k-q)) = -refVector (k-q) := by ext; simp [refVector]
  have flip : frequency (q-k) = frequency (k-q) := by
    rw [← neg_sub k q,frequency,neg,norm_neg,frequency]
  have tri : frequency q ≤ frequency k + frequency (q-k) := ref_length_add q k
  linarith only [tri,flip,small,large]

theorem pack_high_input {N K H : ℝ} {v : Spectrum}
    (off : ∀ k ∉ (log_finite N).toFinset, v k = 0)
    (hk : 0 < K) (kh : 2*K ≤ H) (hn : H ≤ N) (k : RefGrid) (small : frequency k ≤ K) :
    triadInput N v k ≤ triadInput H v k +
      frequency k * (∑ p ∈ (log_finite N).toFinset, frequency p ^ 4 * ‖v p‖ ^ 2) / K^4 := by
  let S := (log_finite N).toFinset
  let B := S \ (log_finite H).toFinset
  let P := fun p => frequency p ^ 4 * ‖v p‖ ^ 2
  have nn (p : RefGrid) : 0 ≤ P p := by unfold P; positivity
  have bound (e : RefGrid ≃ RefGrid) : (∑ q ∈ B, P (e q)) ≤ ∑ p ∈ S, P p := by
    have supp : ∀ p ∉ S, P p = 0 := fun p hp => by simp [P,off p hp]
    have move : Summable (fun i => P (e i)) :=
      e.summable_iff.mpr (summable_of_ne_finset_zero supp)
    refine (move.sum_le_tsum B (fun _ _ => nn _)).trans_eq ?_
    rw [e.tsum_eq P,tsum_eq_sum supp]
  have pair (q : RefGrid) (hq : q ∈ B) :
      2 * K^4 * (triadAltitude k q * ‖v (k-q)‖ * ‖v q‖) ≤
        frequency k * (P (k-q) + P q) := by
    have large : 2*K ≤ frequency q := kh.trans (le_of_not_ge (fun h =>
      (Finset.mem_sdiff.mp hq).2 ((log_finite H).mem_toFinset.mpr h)))
    have more : K ≤ frequency q := by linarith only [hk,large]
    have sq (p : RefGrid) (above : K ≤ frequency p) : K^4 * ‖v p‖^2 ≤ P p :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hk.le above 4) (sq_nonneg _)
    have alt := (triad_altitude_le k q).trans (min_le_left _ _)
    calc
      _ ≤ 2 * K^4 * (frequency k * ‖v (k-q)‖ * ‖v q‖) := by
        have := triad_altitude_nonneg k q
        gcongr
      _ = frequency k * (2 * K^4 * (‖v (k-q)‖ * ‖v q‖)) := by ring
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ?_ (frequency_nonneg _)
        linarith only [sq (k-q) (pair_gap small large),sq q more,
          mul_nonneg (pow_nonneg hk.le 4) (sq_nonneg (‖v (k-q)‖ - ‖v q‖))]
  have sum := Finset.sum_le_sum pair
  rw [← Finset.mul_sum,← Finset.mul_sum,Finset.sum_add_distrib] at sum
  have shifted : (∑ q ∈ B, P (k-q)) ≤ ∑ p ∈ S, P p := bound (Equiv.subLeft k)
  have plain : (∑ q ∈ B, P q) ≤ ∑ p ∈ S, P p := bound (Equiv.refl _)
  have total := sum.trans
    (mul_le_mul_of_nonneg_left (add_le_add shifted plain) (frequency_nonneg k))
  rw [← sub_le_iff_le_add',triadInput,triadInput,
    ← Finset.sum_sdiff_eq_sub (pack_grid_subset hn),le_div_iff₀ (by positivity)]
  change (∑ q ∈ B, triadAltitude k q * ‖v (k-q)‖ * ‖v q‖) * K^4 ≤
    frequency k * ∑ p ∈ S, P p
  linarith only [total]

private theorem ball_moment {K : ℝ} (hk : 1 ≤ K) :
    (∑ k ∈ (log_finite K).toFinset, frequency k ^ 2) ≤ 125*K^5 := by
  calc
    _ ≤ K^4 * viscWeight K := by
      rw [viscWeight,Finset.mul_sum]
      refine Finset.sum_le_sum fun k mem => ?_
      have small : frequency k ≤ K := (log_finite _).mem_toFinset.mp mem
      rcases (frequency_nonneg k).eq_or_lt with hz|hh
      · simp [← hz]
      rw [inv_pow,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
      exact (show frequency k^2 * frequency k^2 = frequency k^4 by ring).le.trans
        (pow_le_pow_left₀ hh.le small 4)
    _ ≤ K^4 * (125*K) := mul_le_mul_of_nonneg_left (formation_weight hk) (by positivity)
    _ = _ := by ring

variable {n : ℕ} {u f : ℝ → Spectrum} {Z : Spectrum} {T t K H : ℝ}

theorem pack_tail_payment (hk : 1 ≤ K) (size : K ≤ (2:ℝ)^n)
    (low : 5000*(1+viscRate (2^n) u t) ≤ K) :
    (∑ k ∈ (log_finite K).toFinset,
      2 * frequency k ^ 2 * ‖velocity frequency (u t) k‖ *
        (residenceViscosity (2^n) u t / K^4)) ≤ residenceViscosity (2^n) u t / K := by
  let S := (log_finite K).toFinset
  let v := velocity frequency (u t)
  let a := fun k => frequency k * ‖v k‖
  have pos := zero_lt_one.trans_le hk
  have nn := visc_rate_nonneg ((2:ℝ)^n) u t
  have localD : (∑ k ∈ S, a k ^ 2) ≤ viscRate (2^n) u t := by
    simp only [a,mul_pow]
    exact Finset.sum_le_sum_of_subset_of_nonneg (pack_grid_subset size)
      (fun _ _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have small : 500 * viscRate (2^n) u t ≤ K := by linarith only [low,nn]
  have work := (Finset.sum_mul_sq_le_sq_mul_sq S frequency a).trans
    (mul_le_mul (ball_moment hk) localD (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
  have cost : 2 * (∑ k ∈ S, frequency k * a k) ≤ K^3 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow]
    linarith only [work,mul_le_mul_of_nonneg_left small (pow_nonneg pos.le 5)]
  have drain : 0 ≤ residenceViscosity (2^n) u t := Finset.sum_nonneg fun _ _ => by positivity
  rw [← Finset.sum_mul]
  refine le_trans (b := K^3 * (residenceViscosity (2^n) u t / K^4)) ?_ ?_
  · apply mul_le_mul_of_nonneg_right _ (by positivity)
    refine le_trans ?_ cost
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ => le_of_eq (by unfold a v; ring)
  exact le_of_eq (by field_simp)

private theorem mode_linear (rule : TriadAbsorbRule) {r x m F P K : ℝ} (hr : 0 < r)
    (cap : F ≤ x * (m + r*P/K^4)) :
    2 * (r * F) ≤ r^2*r*x^2 + m^2/r + 2*r^2*x*(P/K^4) := by
  have work := rule r x m (F - x*(r*P/K^4)) hr (by linarith only [cap])
  rw [mul_div_assoc] at work
  linarith only [work]

/-- At the stopping level, the interaction outside the observed input
ball uses at most the palinstrophy divided by K. -/
theorem pack_observed_input (rule : TriadAbsorbRule) (cut : LogCut (2^n) T Z u f)
    (data : PhysicalData Z) (ht : t ∈ Icc (0:ℝ) T)
    (hk : 1 ≤ K) (kh : 2*K ≤ H) (hn : H ≤ (2:ℝ)^n)
    (low : 5000*(1+viscRate (2^n) u t) ≤ K) :
    2 * triFlow (2^n) u (fun k => packWeight K k ^ 2) t ≤
      bandDiss (2^n) u (packWeight K) t + triadPrefix H u H t + residenceViscosity (2^n) u t / K := by
  let v := velocity frequency (u t)
  let F := velocity frequency (flux refDirection v)
  let L := (log_finite K).toFinset
  let S := (log_finite ((2:ℝ)^n)).toFinset
  have phys : PhysicalData v := cut.physical data (by positivity) t ht
  have off (p : RefGrid) (hp : p ∉ S) : v p = 0 := by
    have above : (2:ℝ)^n < frequency p :=
      lt_of_not_ge (fun h => hp ((log_finite _).mem_toFinset.mpr h))
    simp [v,velocity,cut.support t ht p above]
  have pos := zero_lt_one.trans_le hk
  have mid : K ≤ H := by linarith only [kh,pos]
  have kn := mid.trans hn
  let flow := fun k => packWeight K k ^ 2 * inner ℝ (v k) (F k)
  let loss := fun k => frequency k ^ 2 * packWeight K k ^ 2 * ‖v k‖ ^ 2
  let load := fun k => if 0 < frequency k ∧ frequency k ≤ H then
    triadInput H v k ^ 2 / frequency k else 0
  have eq : triFlow (2^n) u (fun k => packWeight K k ^ 2) t = ∑ k ∈ L, flow k := by
    refine (Finset.sum_subset (f := flow) (pack_grid_subset kn) ?_).symm
    intro k _ h
    have out : ¬ frequency k ≤ K := fun h' => h ((log_finite _).mem_toFinset.mpr h')
    simp [flow,packWeight,out]
  have diss : (∑ k ∈ L, loss k) ≤ bandDiss (2^n) u (packWeight K) t :=
    Finset.sum_le_sum_of_subset_of_nonneg (pack_grid_subset kn)
      (fun _ _ _ => by unfold loss; positivity)
  have input : (∑ k ∈ L, load k) ≤ triadPrefix H u H t := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (pack_grid_subset mid) ?_
    intro k _ _
    unfold load
    split
    · exact div_nonneg (sq_nonneg _) (frequency_nonneg _)
    exact le_rfl
  rw [eq]
  refine le_trans ?_ (add_le_add (add_le_add diss input) (pack_tail_payment hk kn low))
  rw [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k mem => ?_
  have small : frequency k ≤ K := (log_finite _).mem_toFinset.mp mem
  rcases (frequency_nonneg k).eq_or_lt with hz|hh
  · simp [flow,loss,load,packWeight,← hz]
  simp only [flow,loss,load,packWeight,hh,small,small.trans mid,and_self,ite_true,Real.sq_sqrt hh.le]
  exact mode_linear rule hh ((triad_input_row phys off k).trans
    (mul_le_mul_of_nonneg_left (pack_high_input off pos kh hn k small) (norm_nonneg _)))

end PeriodicFlow
