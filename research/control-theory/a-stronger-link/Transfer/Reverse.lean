import Transfer.Solution

/-! # Reciprocity

Reverse the pulses in time and swap their roles. The output amplitude is
unchanged. This is a pairing with a second, forward, dissipative experiment.
It never requires reversing dissipation in the laboratory. -/
namespace Chain
open Set
noncomputable section

variable {l r g K F : ℝ} {p s : ℝ → ℝ} {z w : Amplitudes}

def mirror (p : ℝ → ℝ) (t : ℝ) : ℝ := p (-t)

theorem mirror_cont (hp : Continuous p) : Continuous (mirror p) := hp.comp continuous_neg

theorem mirror_cost (p : ℝ → ℝ) (l r : ℝ) : fluence (mirror p) (-r) (-l) = fluence p l r := by
  simpa only [neg_neg, fluence, mirror] using intervalIntegral.integral_comp_neg
    (a := -r) (b := -l) (fun t => (p t)^2)

private def pairing (z w : Amplitudes) (t : ℝ) : ℝ :=
  z.x t * w.y (-t) + z.a t * w.b (-t) + z.b t * w.a (-t) + z.y t * w.x (-t)

private theorem pairing_deriv (hz : Motion g K p s l r z)
    (hw : Motion g K (mirror s) (mirror p) (-r) (-l) w)
    (t : ℝ) (ht : t ∈ Icc l r) :
    HasDerivWithinAt (pairing z w) 0 (Icc l r) t := by
  have maps : MapsTo (fun u : ℝ => -u) (Icc l r) (Icc (-r) (-l)) :=
    fun _ hu => ⟨neg_le_neg hu.2, neg_le_neg hu.1⟩
  have hm := maps ht
  have hd := (hasDerivAt_neg t).hasDerivWithinAt (s := Icc l r)
  have d₁ := (hz.input t ht).mul ((hw.output (-t) hm).comp t hd maps)
  have d₂ := (hz.first t ht).mul ((hw.second (-t) hm).comp t hd maps)
  have d₃ := (hz.second t ht).mul ((hw.first (-t) hm).comp t hd maps)
  have d₄ := (hz.output t ht).mul ((hw.input (-t) hm).comp t hd maps)
  refine (((d₁.add d₂).add d₃).add d₄).congr_deriv ?_
  simp only [Function.comp_apply,mirror,neg_neg]
  ring

theorem reciprocal (hlr : l ≤ r) (hz : Motion g K p s l r z)
    (hw : Motion g K (mirror s) (mirror p) (-r) (-l) w)
    (iz : Prepared z l) (iw : Prepared w (-r)) : z.y r = w.y (-l) := by
  have hd := pairing_deriv hz hw
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hlr
    (f := pairing z w) (f' := fun _ => 0)
    (fun t ht => (hd t ht).continuousWithinAt)
    (fun t ht => (hd t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
    intervalIntegrable_const
  rcases iz with ⟨h₁,h₂,h₃,h₄⟩
  rcases iw with ⟨h₅,h₆,h₇,h₈⟩
  simp [pairing,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈] at H
  linarith

/-- An exact equality of attainable populations, even before taking a supremum. -/
theorem same_outputs (g K F : ℝ) : outputs g K F .pump = outputs g K F .stokes := by
  ext a
  constructor
  · rintro ⟨l,r,p,s,z,hlr,hp,hs,iz,hz,hb,rfl⟩
    obtain ⟨w,iw,hw⟩ := exists_motion (neg_le_neg hlr) g K (mirror_cont hs) (mirror_cont hp)
    refine ⟨-r,-l,mirror s,mirror p,w,neg_le_neg hlr,mirror_cont hs,mirror_cont hp,iw,hw,?_,?_⟩
    · exact (mirror_cost p l r).trans_le hb
    · rw [reciprocal hlr hz hw iz iw]
  · rintro ⟨l,r,p,s,z,hlr,hp,hs,iz,hz,hb,rfl⟩
    obtain ⟨w,iw,hw⟩ := exists_motion (neg_le_neg hlr) g K (mirror_cont hs) (mirror_cont hp)
    refine ⟨-r,-l,mirror s,mirror p,w,neg_le_neg hlr,mirror_cont hs,mirror_cont hp,iw,hw,?_,?_⟩
    · exact (mirror_cost s l r).trans_le hb
    · rw [reciprocal hlr hz hw iz iw]

end
end Chain
