import Fast.Stop

/-! # Strong coupling has its own sharp limit

The result concerns the supremum over all finite experiments for
each coupling. Neither the controls nor the observation window are
required to be independent of K. -/
namespace Chain
open Set Filter Topology
noncomputable section

variable {g K P S : ℝ}

theorem joint_nonempty (K : ℝ) (g : ℝ) (hp : 0 ≤ P) (hs : 0 ≤ S) :
    (joint g K P S).Nonempty := by
  obtain ⟨z,iz,hz⟩ := exists_motion (le_refl (0:ℝ)) g K
    (continuous_const (y := (0:ℝ))) (continuous_const (y := (0:ℝ)))
  exact ⟨_,⟨0,0,_,_,z,le_rfl,continuous_const,continuous_const,iz,hz,
    by simpa [fluence] using hp,by simpa [fluence] using hs,rfl⟩⟩

theorem simple_ceiling (hg : 0 < g) (hp : 0 < P) (hs : 0 < S) (K : ℝ) :
    P*S/((P+2*g)*(S+2*g)) ∈ upperBounds (joint g K P S) := by
  intro z hz
  obtain ⟨_,_,_,_,h⟩ := observations hp hs hz
  exact h.simple hg hp hs

theorem joint_bdd (hg : 0 < g) (hp : 0 < P) (hs : 0 < S) (K : ℝ) :
    BddAbove (joint g K P S) := ⟨_,simple_ceiling hg hp hs K⟩

namespace Fast

private theorem estimates (hg : 0 < g) (hp : 0 < P) (hps : P ≤ S) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ K : ℝ in atTop, |sSup (joint g K P S)-fast_value g P S| ≤ C/K := by
  let Z := width g P S
  have hs := hp.trans_le hps
  have hz : P ≤ Z := le_min hps (by linarith)
  have hz' : Z ≤ S := min_le_left _ _
  obtain ⟨q⟩ := target hg hp hz
  let c := Z*((Z-P)/2)*leakage g P S/q.M
  have c₀ : 0 ≤ c := by
    have := q.mpos
    have := sub_nonneg.mpr hz
    have := q.hz
    unfold c leakage
    positivity
  have he := q.error_pos
  refine ⟨4*q.error+c,by positivity,?_⟩
  filter_upwards [eventually_gt_atTop q.cutoff,eventually_ge_atTop q.error] with K hk hE
  have k := he.trans_le hE
  obtain ⟨y,hy,lo⟩ := q.lower k hk hE
  have hl : joint g K P Z ⊆ joint g K P S := by
    rintro _ ⟨l,r,p,s,w,hr,hp,hs,iz,hw,bp,bs,rfl⟩
    exact ⟨l,r,p,s,w,hr,hp,hs,iz,hw,bp,bs.trans hz',rfl⟩
  have value : fast_value g P S = P*Z/q.M^2 := by rw [ordered hps,q.tune]
  have hi : sSup (joint g K P S) ≤ P*Z/q.M^2+c/K :=
    csSup_le (joint_nonempty K g hp.le hs.le) fun _ hx =>
      upper hg k hp hps (show Z = width g P S from rfl) q.tune hx
  have h := le_csSup (joint_bdd hg hp hs K) (hl hy)
  rw [value,abs_le,add_div,mul_div_assoc]
  constructor <;> linarith only [lo,hi,h,div_nonneg c₀ k.le,div_pos he k]

theorem strict (hg : 0 < g) (hp : 0 < P) (hps : P < S) :
    fast_value g P S < P*S/((P+2*g)*(S+2*g)) := by
  have hs := hp.trans hps
  rw [ordered hps.le,width,rate]
  rcases le_total S (P+4*g) with h | h
  · rw [min_eq_left h,div_lt_div_iff₀ (by positivity) (by positivity)]
    have e := mul_pos (mul_pos hp hs) (sq_pos_of_pos (sub_pos.mpr hps))
    linarith only [e]
  · rw [min_eq_right h,show (P+(P+4*g)+4*g)/2 = P+4*g by ring]
    have he : P*(P+4*g)/(P+4*g)^2 = P/(P+4*g) := by field_simp
    rw [he,div_lt_div_iff₀ (by positivity) (by positivity)]
    have e := mul_pos (mul_pos hp hg) (show 0 < S-P-2*g by linarith)
    linarith only [e]

end Fast

/-- An inverse-coupling bound, uniform over the window and both controls. -/
theorem fast_rate (hg : 0 < g) (hp : 0 < P) (hs : 0 < S) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ K : ℝ in atTop, |sSup (joint g K P S)-fast_value g P S| ≤ C/K := by
  rcases le_total P S with h | h
  · exact Fast.estimates hg hp h
  simpa only [joint_swap g _ S P,Fast.swap g S P] using Fast.estimates hg hs h

/-- Exact limiting population as the strength of the middle coupling tends to infinity. -/
theorem fast_limit (hg : 0 < g) (hp : 0 < P) (hs : 0 < S) :
    Tendsto (fun K => sSup (joint g K P S)) atTop (𝓝 (fast_value g P S)) := by
  obtain ⟨C,hC,H⟩ := fast_rate hg hp hs
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [H,eventually_gt_atTop (C/ε)] with K hk he'
  have k := (div_pos hC he).trans he'
  rw [Real.dist_eq]
  exact hk.trans_lt ((div_lt_iff₀ k).mpr (by rw [mul_comm]; exact (div_lt_iff₀ he).mp he'))

theorem fast_strict (hg : 0 < g) (hp : 0 < P) (hs : 0 < S) (hne : P ≠ S) :
    fast_value g P S < P*S/((P+2*g)*(S+2*g)) := by
  rcases lt_or_gt_of_ne hne with h | h
  · exact Fast.strict hg hp h
  simpa only [Fast.swap g S P,mul_comm S P,mul_comm (S+2*g) (P+2*g)] using Fast.strict hg hs h

/-- Fixed unequal budgets lose a positive amount at all sufficiently
large couplings even though the simple bound is coupling-independent. -/
theorem fast_gap (hg : 0 < g) (hp : 0 < P) (hs : 0 < S) (hne : P ≠ S) :
    ∀ᶠ K : ℝ in atTop, ∃ U < envelope g K P S, ∀ z ∈ joint g K P S, z ≤ U := by
  have h := (fast_limit hg hp hs).eventually (gt_mem_nhds (fast_strict hg hp hs hne))
  filter_upwards [h,eventually_gt_atTop ((P+2*g)*(S+2*g)+1)] with K hK hk
  have e : (P+2*g)*(S+2*g) < 4*K^2 := by nlinarith only [hk,sq_nonneg (K-1)]
  rw [envelope,ite_eq_right e.not_ge]
  exact ⟨_,hK,fun _ hz => le_csSup (joint_bdd hg hp hs K) hz⟩

end
end Chain
