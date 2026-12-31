import Contrast.Comparison
import Contrast.Pulse
import Coupling.Sensitivity

/-! # A tenfold stronger link can cost over one ninth of the optimum

g=1, P=1/5, S=269/50. Both caps are strictly below the threshold
even at K=5/2. Every experiment at K=25 has output at most 4/75,
whereas at K=5/2 some finite experiment exceeds 3/50. -/
namespace Chain
noncomputable section

private theorem log_five : Real.log 5 ≤ 161/100 := by
  apply (Real.log_le_iff_le_exp (by norm_num)).mpr
  apply le_trans _ (Real.sum_le_exp_of_nonneg (by norm_num) 8)
  norm_num [Finset.sum_range_succ,Nat.factorial]

theorem slow_link :
    301/5000 < sSup (joint 1 (5/2) (1/5) (269/50)) := by
  let r := 4*Real.log 4
  have tau : (1:ℝ)/4*r = Real.log 4 := by unfold r; ring
  have progress : ramp (1/4) r = 4/5 := by
    rw [ramp,tau,Real.exp_log (by norm_num)]
    norm_num
  have paid : (1:ℝ)/4*ramp (1/4) r+
      critical_slope 1 (5/2) (1/4)*Real.log (1+Real.exp (1/4*r)) ≤ 269/50 := by
    rw [progress,tau,Real.exp_log (by norm_num),show (1:ℝ)+4=5 by norm_num]
    unfold critical_slope
    linarith only [log_five]
  refine lt_of_lt_of_le ?_ (cut_lower (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by rw [progress]; norm_num) paid)
  rw [progress]
  norm_num [limit]

theorem fast_link :
    sSup (joint 1 25 (1/5) (269/50)) ≤ 4/75 := by
  refine csSup_le (joint_nonempty _ _ (by norm_num) (by norm_num)) ?_
  rintro _ ⟨l,r,p,s,z,hlr,hp,hs,iz,hz,bp,bs,rfl⟩
  exact Contrast.comparison hlr hp hs iz hz bp bs

/-- Increasing the middle coupling by a factor of ten reduces the
supremum of the reachable population by more than one ninth. -/
theorem stronger_is_worse :
    sSup (joint 1 25 (1/5) (269/50)) <
      8/9*sSup (joint 1 (5/2) (1/5) (269/50)) := by
  linarith only [slow_link,fast_link]

/-- The factor 8/9 holds for every K≥25, even as K tends to infinity. -/
theorem beyond {K : ℝ} (hk : 25 ≤ K) :
    sSup (joint 1 K (1/5) (269/50)) <
      8/9*sSup (joint 1 (5/2) (1/5) (269/50)) := by
  have pos : 0 < K := by linarith
  let q := 25/K
  have ratio : K*q = 25 := mul_div_cancel₀ _ pos.ne'
  have small : q^2 ≤ 1 := pow_le_one₀ (by unfold q; positivity) ((div_le_one pos).mpr hk)
  have bound : sSup (joint 1 K (1/5) (269/50)) ≤ 2673/50000 := by
    refine csSup_le (joint_nonempty _ _ (by norm_num) (by norm_num)) ?_
    rintro _ ⟨l,r,p,s,z,hlr,hp,hs,iz,hz,bp,bs,rfl⟩
    have H := Contrast.weighted ratio small hlr hp hs iz hz bp bs
    linarith only [H,sq_nonneg (q*z.y r)]
  linarith only [bound,slow_link]

private theorem weak {K : ℝ} (hk : 0 ≤ K) (small : K ≤ 1) :
    sSup (joint 1 K (1/5) (269/50)) ≤ 1/20 := by
  refine csSup_le (joint_nonempty _ _ (by norm_num) (by norm_num)) ?_
  rintro _ ⟨l,r,p,s,z,hlr,hp,hs,iz,hz,bp,_,rfl⟩
  rcases hk.eq_or_lt with e | e
  · have H := hz.flow hlr
    have h : 0 ≤ fluence z.b l r := intervalIntegral.integral_nonneg hlr fun _ _ => sq_nonneg _
    rw [← e] at H
    simp only [right,iz.2.2.1,iz.2.2.2] at H
    linarith only [H,h,sq_nonneg (z.b r)]
  have cap : (1/5:ℝ)^2 ≤ 4*(1^2+K^2) := by linarith only [sq_nonneg K]
  refine (upper hlr (by norm_num) e (by norm_num) cap hp hs hz iz (Or.inl bp)).trans ?_
  unfold limit
  rw [div_le_iff₀ (by positivity)]
  linarith only [pow_le_pow_left₀ hk small 2]

/-- At these fixed unequal budgets, there is a best finite middle
coupling. Every coupling outside (1,25) loses over one ninth relative
to this optimum. The optimizing pulse remains a supremum. -/
theorem interior_optimum :
    ∃ J ∈ Set.Ioo (1:ℝ) 25, ∀ K : ℝ, 0 ≤ K →
      sSup (joint 1 K (1/5) (269/50)) ≤ sSup (joint 1 J (1/5) (269/50)) ∧
      (K ∉ Set.Ioo (1:ℝ) 25 →
        sSup (joint 1 K (1/5) (269/50)) < 8/9*sSup (joint 1 J (1/5) (269/50))) := by
  let v := fun K => sSup (joint 1 K (1/5) (269/50))
  have h : Continuous v := coupling_continuous (by norm_num) (by norm_num) (by norm_num)
  have mem : (5/2:ℝ) ∈ Set.Icc (1:ℝ) 25 := by norm_num
  obtain ⟨J,hJ,hbest⟩ := isCompact_Icc.exists_isMaxOn ⟨_,mem⟩ h.continuousOn
  have best : v (5/2) ≤ v J := hbest mem
  have start : 301/5000 < v (5/2) := slow_link
  have tail (K : ℝ) (hk : 0 ≤ K) (out : K ∉ Set.Ioo (1:ℝ) 25) : v K < 8/9*v J := by
    simp only [Set.mem_Ioo,not_and_or,not_lt] at out
    rcases out with low | high
    · have a : v K ≤ 1/20 := weak hk low
      linarith only [a,start,best]
    · have a : v K < 8/9*v (5/2) := beyond high
      linarith only [a,best]
  refine ⟨J,?_,fun K hk => ⟨?_,tail K hk⟩⟩
  · by_contra out
    linarith only [tail J (by linarith only [hJ.1]) out,best,start]
  · by_cases inside : K ∈ Set.Ioo (1:ℝ) 25
    · exact hbest (Set.Ioo_subset_Icc_self inside)
    · change v K ≤ v J
      linarith only [tail K hk inside,best,start]

end
end Chain
