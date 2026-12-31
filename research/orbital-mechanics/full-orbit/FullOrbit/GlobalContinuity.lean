import FullOrbit.GlobalData

/-! Continuity of the five observations with a varying physical end time.
An error bound uniform in time is only required relative to a fixed member
of the family. -/

noncomputable section
namespace FullOrbit.Global
open Set Real Wind OrbitLoss Chart

variable {T F : ℝ} {X : Type*} [PseudoMetricSpace X] {K : Set X}
  {q θ r p : X → ℝ → ℝ} {t M : X → ℝ}

theorem continuous_shot (hf : 0 < F)
    (d : ∀ u ∈ K, Capped T F id (q u)) (e : ∀ u ∈ K, q u T ≤ 1)
    (n : ∀ u ∈ K, Newton T (θ u) (q u) (r u) (p u))
    (mt : MapsTo t K (Icc 0 T)) (ct : ContinuousOn t K) (cm : ContinuousOn M K)
    (spread : ∀ u ∈ K, ∃ E : X → ℝ, Continuous E ∧ E u = 0 ∧
      ∀ v ∈ K, ∀ s ∈ Icc 0 T, |q v s - q u s| ≤ E v) :
    ContinuousOn (fun u => shot (t u) (M u) (θ u) (r u) (p u)) K := by
  let G := fun u s => (θ u s,r u s,p u s)
  have hc : ContinuousOn (fun u => G u (t u)) K := by
    apply Metric.continuousOn_iff.mpr
    intro u hu ε he
    obtain ⟨E,ce,ez,bound⟩ := spread u hu
    have ch : Continuous (fun v => (1+2*T)*exp (10*T)*E v) := continuous_const.mul ce
    obtain ⟨a,ha,ca⟩ := Metric.continuous_iff.mp ch u (ε/2) (by positivity)
    have cs : ContinuousOn (G u ∘ t) K :=
      ((n u hu).turn.cont.prodMk ((n u hu).cr.prodMk (n u hu).cp)).comp ct mt
    obtain ⟨b,hb,cb⟩ := Metric.continuousOn_iff.mp cs u hu (ε/2) (by positivity)
    refine ⟨min a b,lt_min ha hb,?_⟩
    intro v hv h
    obtain ⟨h₁,h₂⟩ := lt_min_iff.mp h
    have ha' := ca v h₁
    rw [ez,mul_zero,Real.dist_eq,sub_zero] at ha'
    have ht := mt hv
    have hT := ht.1.trans ht.2
    have hδ := (abs_nonneg _).trans (bound v hv _ ht)
    have hl := HalfOrbit.stability ((n v hv).restrict ht.2) ((n u hu).restrict ht.2)
      ((d v hv).restrict ht.2) ((d u hu).restrict ht.2) ht.1 hf
      ((LongWind.of_cap hf.le (d v hv) (e v hv)).bounds ht).2
      ((LongWind.of_cap hf.le (d u hu) (e u hu)).bounds ht).2 hδ
      (fun s hs => bound v hv s (Icc_subset_Icc_right ht.2 hs))
    have step : dist (G v (t v)) (G u (t v)) < ε/2 := by
      simp only [G,Prod.dist_eq,Real.dist_eq]
      refine lt_of_le_of_lt (hl.trans ?_) ((le_abs_self _).trans_lt ha')
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (by linarith [ht.2]) (exp_le_exp.mpr (by linarith [ht.2]))
          (exp_pos _).le (by positivity)) hδ
    exact (dist_triangle _ (G u (t v)) _).trans_lt
      ((add_lt_add step (cb v hv h₂)).trans_eq (add_halves ε))
  exact (ct.prodMk ((hc.snd.fst.inv₀ (fun u hu => ((n u hu).positive _ (mt hu)).ne')).prodMk
    (hc.snd.snd.prodMk cm))).prodMk hc.fst

end FullOrbit.Global
