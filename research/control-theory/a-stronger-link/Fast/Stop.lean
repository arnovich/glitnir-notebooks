import Fast.Target

/-! # Reaching the prescribed occupation before a finite horizon -/
namespace Chain.Fast.Target
open Set
noncomputable section

variable {g P K Z δ η T : ℝ} {p s : ℝ → ℝ} {z : Amplitudes} (q : Target g P Z)

theorem reach (hk : 0 < K) (hd : 0 < δ) (hd' : δ ≤ 1) (hη : 0 ≤ η) (hη' : η < 1)
    (h : K*η = q.cutoff) (ht : 0 ≤ T)
    (long : (K+(2*g+Z)/2)*(2*q.F) < K*δ^2*T)
    (v : Trial g K q.M q.N δ T p s z) :
    ∃ t ∈ Icc 0 T, max (A q.M z t) (B q.N z t) = (1-η)*q.F := by
  let f := fun t => max (A q.M z t) (B q.N z t)
  have f₀ : f 0 = 0 := by simp [f,A,B,v.start.1,v.start.2.2.2]
  have ha := v.a_rate q.mpos
  have hb := v.b_rate q.npos
  have ca : ContinuousOn (A q.M z) (Icc 0 T) := fun t ht => (ha t ht).continuousWithinAt
  have cb : ContinuousOn (B q.N z) (Icc 0 T) := fun t ht => (hb t ht).continuousWithinAt
  have cf : ContinuousOn f (Icc 0 T) := by unfold f; fun_prop
  have hi : f 0 ≤ (1-η)*q.F := by
    rw [f₀]
    exact mul_nonneg (sub_nonneg.mpr hη'.le) q.fpos.le
  suffices ∃ t ∈ Icc 0 T, (1-η)*q.F ≤ f t by
    obtain ⟨t,ht,hu⟩ := this
    have sub := Icc_subset_Icc (le_refl 0) ht.2
    obtain ⟨r,hr,he⟩ := intermediate_value_Icc ht.1 (cf.mono sub)
      (show (1-η)*q.F ∈ Icc _ _ from ⟨hi,hu⟩)
    exact ⟨r,sub hr,he⟩
  by_contra! less
  let c := K+(2*g+Z)/2
  have hg := q.hg
  have hz := q.hz
  have hc : 0 < c := by unfold c; positivity
  have H : MonotoneOn (fun t => c*(A q.M z t+B q.N z t)-K*δ^2*t) (Icc 0 T) := by
    refine Shoot.increasing (d := fun t => c*occupied z t-K*δ^2) ?_ ?_
    · intro t hu
      refine ((((ha t hu).add (hb t hu)).const_mul c).sub
        (((hasDerivAt_id' t).const_mul (K*δ^2)).hasDerivWithinAt)).congr_deriv ?_
      unfold occupied
      ring
    · intro t hu
      exact sub_nonneg.mpr (q.active hk hη h (v.ledger hg q.mpos q.npos hd hd' hu) (less t hu).le)
  have h₀ : A q.M z 0+B q.N z 0 = 0 := by simp [A,B,v.start.1,v.start.2.2.2]
  have bound := H (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht
  change c*(A q.M z 0+B q.N z 0)-K*δ^2*0 ≤ _ at bound
  rw [h₀] at bound
  have limit : f T < q.F := (less T (right_mem_Icc.mpr ht)).trans_le
    (by linarith only [mul_nonneg hη q.fpos.le])
  obtain ⟨a,b⟩ := max_lt_iff.mp limit
  have short : c*(A q.M z T+B q.N z T) < c*(2*q.F) :=
    mul_lt_mul_of_pos_left (by linarith only [a,b]) hc
  change c*(2*q.F) < _ at long
  linarith only [bound,short,long]

theorem stopped (hk : 0 < K) (hd : 0 < δ) (hd' : δ ≤ 1) (hη : 0 ≤ η) (hη' : η < 1)
    (h : K*η = q.cutoff) :
    ∃ (t : ℝ) (p s : ℝ → ℝ) (w : Amplitudes), 0 ≤ t ∧
      Continuous p ∧ Continuous s ∧ Motion g K p s 0 t w ∧ fluence p 0 t ≤ P ∧
      fluence s 0 t ≤ Z ∧ defect w 0 = δ^2 ∧
      0 ≤ q.N*q.F-w.y t ∧ q.N*q.F-w.y t ≤ q.error/K := by
  let T := ((K+(2*g+Z)/2)*(2*q.F)+1)/(K*δ^2)
  have hg := q.hg
  have hz := q.hz
  have hf := q.fpos
  have ht : 0 ≤ T := by unfold T; positivity
  have long : (K+(2*g+Z)/2)*(2*q.F) < K*δ^2*T := by
    unfold T
    rw [mul_div_cancel₀ _ (by positivity)]
    linarith
  obtain ⟨p,s,w,v⟩ := trial hg K q.M q.N hd hd' ht
  obtain ⟨t,hu,hit⟩ := q.reach hk hd hd' hη hη' h ht long v
  obtain ⟨_,_,a,b⟩ := v.prices q.mpos q.npos hu
  have H : max (A q.M w t) (B q.N w t) ≤ q.F := by
    rw [hit]
    linarith only [mul_nonneg hη q.fpos.le]
  have acc := q.accurate hk hd hd' hη h (v.ledger hg q.mpos q.npos hd hd' hu) hit
  rw [show q.N*B q.N w t = w.y t from mul_div_cancel₀ _ q.npos.ne'] at acc
  refine ⟨t,p,s,w,hu.1,v.cp,v.cs,v.restrict_trial hu,?_,?_,?_,acc⟩
  · exact a.trans_le ((mul_le_mul_of_nonneg_left (max_le_iff.mp H).1
      (sq_nonneg _)).trans_eq q.costP)
  · exact b.trans_le ((mul_le_mul_of_nonneg_left (max_le_iff.mp H).2
      (sq_nonneg _)).trans_eq q.costZ)
  · simp [defect,v.start.1,v.start.2.1,v.start.2.2.1,v.start.2.2.2]

theorem lower (hk : 0 < K) (hc : q.cutoff < K) (he : q.error ≤ K) :
    ∃ y ∈ joint g K P Z, P*Z/q.M^2-4*(q.error/K) ≤ y := by
  let δ := q.error/K
  let η := q.cutoff/K
  have hd : 0 < δ := div_pos q.error_pos hk
  have hd' : δ ≤ 1 := (div_le_one hk).mpr he
  have hη : 0 < η := div_pos q.cutoff_pos hk
  have hη' : η < 1 := (div_lt_one hk).mpr hc
  obtain ⟨t,p,s,w,ht,cp,cs,hw,bp,bs,init,h₁,h₂⟩ :=
    q.stopped hk hd hd' hη.le hη' (mul_div_cancel₀ _ hk.ne')
  obtain ⟨z,iz,hz⟩ := exists_motion ht g K cp cs
  refine ⟨(z.y t)^2,⟨0,t,p,s,z,ht,cp,cs,iz,hz,bp,bs,rfl⟩,?_⟩
  rw [← q.output]
  exact reset_bound ht q.hg hd (mul_pos q.npos q.fpos).le q.amp_le hw init.le
    (pow_le_pow_left₀ h₁ h₂ 2) iz hz

end
end Chain.Fast.Target
