import FullOrbit.Matching

/-! The four test scores recover the entire orbit at each angle. -/

noncomputable section
namespace FullOrbit
open Set Real MeasureTheory OrbitLoss

variable {L F s T : ℝ} {X Y : Arc L}

lemma Agrees.prefix (h : Agrees X Y) (hf : 0 < F)
    (hx : Capped L F X.t X.q) (hy : Capped L F Y.t Y.q)
    (K : Test (field X Y)) (hs : s ∈ Icc 0 L) : K.score s = 0 := by
  have sub : uIcc 0 s ⊆ uIcc 0 L := by
    rw [uIcc_of_le X.ht,uIcc_of_le hs.1]
    exact Icc_subset_Icc_right hs.2
  have ac := (K.score_ac hf hx hy).mono sub
  have eq := ac.integral_deriv_eq_sub
  rw [K.initial,sub_zero] at eq
  rw [← eq]
  have ez : (∫ t in (0:ℝ)..s, deriv K.score t) = ∫ _ in (0:ℝ)..s, (0:ℝ) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [h,K.deriv_ae hf hx hy,volume.ae_ne L] with t ht dt ne hi
    rw [uIoc_of_le hs.1] at hi
    have hh : t ∈ Ioo 0 L := ⟨hi.1,lt_of_le_of_ne (hi.2.trans hs.2) ne⟩
    simp [dt hh,gap,ht hh]
  rw [ez,intervalIntegral.integral_zero]

private lemma values (B : Basis (field X Y)) (hs : s ∈ Ioc 0 L)
    (hh : ∀ K : Test (field X Y), K.score s = 0) : X.t s = Y.t s ∧ X.q s = Y.q s := by
  obtain ⟨W,hw,_⟩ := (field X Y).solve X.ht 1 0 0 0
  let V := B.third W s
  have k : V.k s = 0 := by
    change (B.second W s).k s - _ * (B.second B.V s).k s = 0
    rw [B.sk _ hs,B.sk _ hs,mul_zero,sub_zero]
  have v : V.v s = 0 := by
    change (B.second W s).v s - _ * (B.second B.V s).v s = 0
    rw [B.sv _ hs,B.sv _ hs,mul_zero,sub_zero]
  have j : V.j s = 0 := sub_eq_zero.mpr (div_mul_cancel₀ _ (B.gne s hs)).symm
  have b : V.b ≠ 0 := fun h => one_ne_zero (hw.symm.trans (B.final W hs h))
  have et : X.t s = Y.t s := by
    have hz := hh V
    simp only [Test.score,Test.raw,k,v,j,zero_mul,mul_zero,sub_zero,add_zero,zero_sub,
      neg_eq_zero] at hz
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left b)
  have ex : Y.x s = X.x s := by
    have hz := hh (B.second B.V s)
    simp only [Test.score,Test.raw,B.sk _ hs,B.sv _ hs,et,zero_mul,mul_zero,
      sub_zero,zero_add,sub_self] at hz
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (B.gne _ hs))
  have ep : X.p s = Y.p s := by
    have hz := hh (B.first B.U s)
    simp only [Test.score,B.fk _ hs,ex,et,zero_mul,mul_zero,zero_sub,add_zero,sub_zero,
      sub_self,neg_eq_zero] at hz
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (B.une _ hs))
  have hz := hh B.T
  simp only [Test.score,ex,ep,et,sub_self,sub_zero,mul_zero,add_zero] at hz
  exact ⟨et,sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (B.tne _ hs))⟩

theorem Agrees.physical (h : Agrees X Y) (hf : 0 < F)
    (hx : Capped L F X.t X.q) (hy : Capped L F Y.t Y.q)
    (sep : Separated (field X Y)) {θ q r p φ f R P : ℝ → ℝ}
    (m : Matches X T θ q r p) (n : Matches Y T φ f R P) :
    EqOn q f (Icc 0 T) := by
  obtain ⟨B⟩ := sep.basis X.ht
  intro u hu
  obtain ⟨t,ht,e⟩ := intermediate_value_Icc X.ht X.ct
    (show u ∈ Icc (X.t 0) (X.t L) by rwa [X.t0,m.finish])
  have eq : X.t t = Y.t t ∧ X.q t = Y.q t := by
    rcases ht.1.eq_or_lt with rfl|a
    · simp [X.t0,Y.t0,X.q0,Y.q0]
    exact values B ⟨a,ht.2⟩ (fun K => h.prefix hf hx hy K ht)
  rw [← e,← m.wind t ht,eq.2,n.wind t ht,eq.1]

end FullOrbit
