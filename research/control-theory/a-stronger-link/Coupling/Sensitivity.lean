import Fast.Limit

/-! # Sensitivity to the strength of the middle link

Pair an experiment at coupling K with the reversed experiment at
coupling J. The derivative only sees the difference K−J. Total
dissipation in the two runs bounds its integral uniformly in the
duration and the drive shapes. -/
namespace Chain
open Set MeasureTheory
noncomputable section

variable {l r g K J P S : ℝ} {z w : Amplitudes} {p s : ℝ → ℝ}

namespace Coupling

private def dual (z w : Amplitudes) (t : ℝ) : ℝ :=
  z.x t*w.y (-t)+z.a t*w.b (-t)+z.b t*w.a (-t)+z.y t*w.x (-t)

private theorem pairing (hlr : l ≤ r) (hz : Motion g K p s l r z)
    (hw : Motion g J (mirror s) (mirror p) (-r) (-l) w)
    (iz : Prepared z l) (iw : Prepared w (-r)) :
    z.y r-w.y (-l) = (K-J)*(cross z.a (mirror w.a) l r-cross z.b (mirror w.b) l r) := by
  have maps : MapsTo (fun u : ℝ => -u) (Icc l r) (Icc (-r) (-l)) :=
    fun _ hu => ⟨neg_le_neg hu.2,neg_le_neg hu.1⟩
  let f := fun t => z.a t*w.a (-t)
  let h := fun t => z.b t*w.b (-t)
  have hc : ContinuousOn f (Icc l r) :=
    hz.a_cont.mul (hw.a_cont.comp continuous_neg.continuousOn maps)
  have hd : ContinuousOn h (Icc l r) :=
    hz.b_cont.mul (hw.b_cont.comp continuous_neg.continuousOn maps)
  have he (t : ℝ) (ht : t ∈ Icc l r) :
      HasDerivWithinAt (dual z w) ((K-J)*(f t-h t)) (Icc l r) t := by
    have H := maps ht
    have a := (hasDerivAt_neg t).hasDerivWithinAt (s := Icc l r)
    refine (((((hz.input t ht).mul ((hw.output (-t) H).comp t a maps)).add
      ((hz.first t ht).mul ((hw.second (-t) H).comp t a maps))).add
      ((hz.second t ht).mul ((hw.first (-t) H).comp t a maps))).add
      ((hz.output t ht).mul ((hw.input (-t) H).comp t a maps))).congr_deriv ?_
    simp only [Function.comp_apply,mirror,neg_neg,f,h]
    ring
  have H : (∫ t in l..r, (K-J)*(f t-h t)) = dual z w r-dual z w l :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hlr
      (fun t ht => (he t ht).continuousWithinAt)
      (fun t ht => (he t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
      ((continuousOn_const.mul (hc.sub hd)).intervalIntegrable_of_Icc hlr)
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (hc.intervalIntegrable_of_Icc hlr)
      (hd.intervalIntegrable_of_Icc hlr)] at H
  rcases iz with ⟨x,a,b,y⟩
  rcases iw with ⟨u,c,d,v⟩
  simp only [dual,x,a,b,y,u,c,d,v,zero_mul,mul_zero,one_mul,mul_one,zero_add,add_zero] at H
  exact H.symm

private theorem lost (hlr : l ≤ r) (h : Motion g K p s l r z) (iz : Prepared z l) :
    2*g*(fluence z.a l r+fluence z.b l r) ≤ 1 := by
  have H := h.loss hlr
  rw [show population z l = 1 by simp [population,iz.1,iz.2.1,iz.2.2.1,iz.2.2.2]] at H
  have a : 0 ≤ population z r := by unfold population; positivity
  linarith only [a,H]

private theorem readout (hg : 0 < g) (hlr : l ≤ r) (h : Motion g K p s l r z)
    (iz : Prepared z l) : |z.y r| ≤ 1 := by
  have H := Rigidity.state_bound hg h iz (right_mem_Icc.mpr hlr)
  unfold population at H
  have h : (z.y r)^2 ≤ (1:ℝ)^2 := by
    linarith only [H,sq_nonneg (z.x r),sq_nonneg (z.a r),sq_nonneg (z.b r)]
  simpa using sq_le_sq.mp h

theorem perturb (hg : 0 < g) (hlr : l ≤ r) (hz : Motion g K p s l r z)
    (hw : Motion g J (mirror s) (mirror p) (-r) (-l) w)
    (iz : Prepared z l) (iw : Prepared w (-r)) :
    |(z.y r)^2-(w.y (-l))^2| ≤ |K-J|/g := by
  have maps : MapsTo (fun u : ℝ => -u) (Icc l r) (Icc (-r) (-l)) :=
    fun _ hu => ⟨neg_le_neg hu.2,neg_le_neg hu.1⟩
  have a : ContinuousOn (mirror w.a) (Icc l r) := hw.a_cont.comp continuous_neg.continuousOn maps
  have b : ContinuousOn (mirror w.b) (Icc l r) := hw.b_cont.comp continuous_neg.continuousOn maps
  have p := lost hlr hz iz
  have q := lost (neg_le_neg hlr) hw iw
  have f (u : ℝ → ℝ) : fluence (mirror u) l r = fluence u (-r) (-l) := by
    simpa only [neg_neg] using mirror_cost u (-r) (-l)
  rw [← f,← f w.b] at q
  have bound : 2*g*|cross z.a (mirror w.a) l r-cross z.b (mirror w.b) l r| ≤ 1 := by
    rw [← abs_of_pos (show 0 < 2*g by positivity),← abs_mul,abs_le]
    constructor
    · linear_combination (1/2)*p+(1/2)*q+g*square_integral hlr hz.a_cont a (-1) 1+
        g*square_integral hlr hz.b_cont b 1 1
    · linear_combination (1/2)*p+(1/2)*q+g*square_integral hlr hz.a_cont a 1 1+
        g*square_integral hlr hz.b_cont b (-1) 1
  have sum : |z.y r+w.y (-l)| ≤ 2 :=
    (abs_add_le _ _).trans (by linarith only [readout hg hlr hz iz,readout hg (neg_le_neg hlr) hw iw])
  rw [sq_sub_sq,abs_mul,pairing hlr hz hw iz iw,abs_mul,le_div_iff₀ hg]
  have C := mul_le_mul_of_nonneg_left sum
    (show 0 ≤ g*|K-J| *|cross z.a (mirror w.a) l r-cross z.b (mirror w.b) l r| by positivity)
  linear_combination C + |K-J| *bound

private theorem increment (hg : 0 < g) (hp : 0 < P) (hs : 0 < S) (K J : ℝ) :
    sSup (joint g K P S) ≤ sSup (joint g J P S)+|K-J|/g := by
  apply csSup_le (joint_nonempty K g hp.le hs.le)
  rintro _ ⟨l,r,p,s,z,hlr,cp,cs,iz,hz,bp,bs,rfl⟩
  obtain ⟨w,iw,hw⟩ := exists_motion (neg_le_neg hlr) g J (mirror_cont cs) (mirror_cont cp)
  have out : (w.y (-l))^2 ∈ joint g J P S := by
    rw [joint_swap]
    exact ⟨-r,-l,mirror s,mirror p,w,neg_le_neg hlr,mirror_cont cs,mirror_cont cp,iw,hw,
      (mirror_cost s l r).trans_le bs,(mirror_cost p l r).trans_le bp,rfl⟩
  linarith only [(abs_le.mp (perturb hg hlr hz hw iz iw)).2,le_csSup (joint_bdd hg hp hs J) out]

end Coupling

theorem coupling_lipschitz (hg : 0 < g) (hp : 0 < P) (hs : 0 < S) (K J : ℝ) :
    |sSup (joint g K P S)-sSup (joint g J P S)| ≤ |K-J|/g := by
  have a := Coupling.increment hg hp hs K J
  have b := Coupling.increment hg hp hs J K
  rw [abs_sub_comm J K] at b
  rw [abs_le]
  constructor <;> linarith only [a,b]

theorem coupling_continuous (hg : 0 < g) (hp : 0 < P) (hs : 0 < S) :
    Continuous (fun K => sSup (joint g K P S)) := by
  refine LipschitzWith.continuous (K := ⟨1/g,by positivity⟩) ?_
  apply LipschitzWith.of_dist_le_mul
  intro K J
  rw [Real.dist_eq,Real.dist_eq]
  exact (coupling_lipschitz hg hp hs K J).trans_eq (by change _ = 1/g * _; ring)

end
end Chain
