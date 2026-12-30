import PeriodicFlow.NeighbourSpike
import PeriodicFlow.NeighbourStart
import PeriodicFlow.NeighbourStock

/-! Any nonzero terminal correction requires a positive signed excess
from large jumps. The exceptional times work for a whole range of masks. -/
namespace PeriodicFlow
open Filter Set MeasureTheory

variable {Z : Spectrum} {T : ℝ} {n : ℕ}

theorem band_loss_le_drain {z g : ℝ → Spectrum} (cut : LogCut (2^n) T Z z g)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) T) {w : RefGrid → ℝ} (hw : BandWeight w)
    (cap : ∀ q, w q ≤ frequency q) :
    bandLoss (2^n) z w t ≤ farDrain (2^n) z T := by
  have sub : Icc (0:ℝ) t ⊆ Icc (0:ℝ) T := Icc_subset_Icc le_rfl ht.2
  have a := ((band_diss_cont cut w).mono sub).intervalIntegrable_of_Icc (μ := volume) ht.1
  have b := ((twice_visc_cont cut).mono sub).intervalIntegrable_of_Icc (μ := volume) ht.1
  refine le_trans (intervalIntegral.integral_mono_on ht.1 a b ?_) ?_
  · intro r _
    apply Finset.sum_le_sum
    intro k _
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hw.nonneg k) (cap k) 2)
      (sq_nonneg (frequency k))).trans_eq ?_
    ring
  exact intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
    (ae_of_all _ fun r => rise_viscosity_nonneg _ _ r)
    ((twice_visc_cont cut).intervalIntegrable_of_Icc (μ := volume) (ht.1.trans ht.2))

private theorem surplus_parameters {c M : ℝ} (hc : 0 < c) :
    ∃ η κ : ℝ, 0 < η ∧ η ≤ 1 ∧ 0 < κ ∧ 4800*η*M^2 ≤ (c/16)^2 ∧
      10000*κ*M^4 ≤ (c/16)*c/4 := by
  let η := min 1 ((c/16)^2 / (4800*(1+M^2)))
  let κ := ((c/16)*c/4) / (10000*(1+M^4))
  have he : 0 < η := by unfold η; positivity
  have hk : 0 < κ := by unfold κ; positivity
  refine ⟨η,κ,he,min_le_left _ _,hk,?_,?_⟩
  · have e : η ≤ (c/16)^2 / (4800*(1+M^2)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at e
    linarith only [e,he]
  have k : κ * (10000*(1+M^4)) = (c/16)*c/4 := div_mul_cancel₀ _ (by positivity)
  linarith only [k,hk]

private theorem surplus_algebra {P c S I J B E : ℝ} (hc : 0 < c)
    (stock : c*P ≤ S) (small : I ≤ c*P/4) (loss : B ≤ P) (cost : E ≤ (c/16)*c/4*P)
    (bound : c/16*S ≤ c/16*I + 2*(c/16)*(J - (1-2*(c/16))*B) + E) :
    B + c/8*P ≤ J := by
  apply le_of_mul_le_mul_left _ hc
  linarith only [bound, cost, mul_le_mul_of_nonneg_left small hc.le,
    mul_le_mul_of_nonneg_left stock hc.le, mul_le_mul_of_nonneg_left loss (sq_nonneg c)]

variable {u f : ℕ → ℝ → Spectrum}
    (cuts : ∀ i, LogCut (2^i) T Z (u i) (f i)) (data : PhysicalData Z)
    (ht : 0 < T) (fail : ¬ LogRegular Z T)
include cuts data ht fail

theorem first_drain_large (A : ℝ) :
    ∀ᶠ n in atTop, A ≤ farDrain (2^n) (u n) (firstObstruction Z) := by
  obtain ⟨pos,last,spec⟩ := first_obstruction_spec cuts data ht fail
  filter_upwards [far_drain_obstruction (fun i => (cuts i).shorten last) data pos
    (fun reg => lt_irrefl _ ((spec _).mp reg)) |A|, eventually_ge_atTop (1:ℕ)] with n hp hn
  have one : (1:ℝ) ≤ n := by exact_mod_cast hn
  exact (le_abs_self A).trans ((le_mul_of_one_le_right (abs_nonneg A)
    (one_le_pow₀ one)).trans hp.le)

/-- Along one infinite subsequence and on a common closed set occupying
at least half of each final window, even the retained signed work beats
all the weighted dissipation by a fixed fraction of the full drain. -/
theorem first_jump_burst_levels (cubic : CubicBarrier) (rule : NeighbourRule)
    (bad : ¬ Tendsto (transferFraction u (firstObstruction Z)) atTop (nhds 1)) :
    ∃ a b η κ γ K : ℝ, 0 < a ∧ 0 < b ∧ 0 < η ∧ 0 < κ ∧ 0 < γ ∧ 0 < K ∧
      ∃ᶠ n in atTop,
      let P := farDrain (2^n) (u n) (firstObstruction Z)
      let w := bandRamp (a * Real.sqrt P) (b * P)
      0 < P ∧ 1 ≤ κ*P ∧ K/P ≤ firstObstruction Z ∧
      ∃ r ∈ Icc (firstObstruction Z - K/P) (firstObstruction Z - K/(2*P)),
        r ≤ firstObstruction Z - P⁻¹ ^ 2 ∧ viscRate (2^n) (u n) r ≤ 2*γ*P ∧
        ∃ S : Set ℝ, IsClosed S ∧ S ⊆ Icc (firstObstruction Z - P⁻¹ ^ 2) (firstObstruction Z) ∧
          P⁻¹ ^ 2 / 2 ≤ volume.real S ∧ ∀ s ∈ S,
          8*γ*P ≤ viscRate (2^n) (u n) s ∧ ∀ h : ℝ, 1 ≤ h → h^3 ≤ κ*P →
            ∀ z : ℝ, z = 0 ∨ z = r →
              bandLoss (2^n) (u n) w s - bandLoss (2^n) (u n) w z + γ*P ≤
              jumpWork (2^n) (u n) w h η s - jumpWork (2^n) (u n) w h η z := by
  obtain ⟨a,b,c,ha,hb,hc,often⟩ := first_ramp_spike cuts data ht fail cubic bad
  obtain ⟨η,κ,he,he1,hk,price,budget⟩ := surplus_parameters (M := mass Z) hc
  obtain ⟨time,last,_⟩ := first_obstruction_spec cuts data ht fail
  let K := (4*mass Z^2+1)/c
  have Kpos : 0 < K := by unfold K; positivity
  have size : 4*mass Z^2 < c*K := by
    unfold K
    rw [mul_div_cancel₀ _ hc.ne']
    linarith
  have small := first_drain_large cuts data ht fail (4*mass (velocity frequency Z)^2/c)
  have grows := first_drain_large cuts data ht fail (1/κ)
  have fits := first_drain_large cuts data ht fail (K/firstObstruction Z)
  have scale := first_drain_large cuts data ht fail (2/K)
  refine ⟨a,b,η,κ,c/8,K,ha,hb,he,hk,by positivity,Kpos,
    (often.and_eventually (small.and (grows.and (fits.and scale)))).mono ?_⟩
  rintro i ⟨⟨pos,fit,many⟩,init,big,room,wide⟩
  let τ := firstObstruction Z
  let P := farDrain (2^i) (u i) τ
  let L := a * Real.sqrt P
  let H := b * P
  let w := bandRamp L H
  let W := Icc (τ - P⁻¹ ^ 2) τ
  let S := {s : ℝ | s ∈ W ∧ c*P ≤ bandStock (2^i) (u i) w s}
  have cut := (cuts i).shorten last
  have pos' : 0 < P := pos
  have window : K/P ≤ τ := (div_le_iff₀' pos').mpr ((div_le_iff₀ time).mp room)
  obtain ⟨r,mem,low⟩ := low_start cut data pos' hc Kpos size window
  have before : r ≤ τ - P⁻¹ ^ 2 := by
    refine mem.2.trans (sub_le_sub_left ?_ τ)
    have k : 2 ≤ K*P := (div_le_iff₀' Kpos).mp wide
    field_simp
    linarith only [k]
  have sub : W ⊆ Icc 0 τ := Icc_subset_Icc (sub_nonneg.mpr fit) le_rfl
  have closed : IsClosed S := isClosed_Icc.isClosed_le continuousOn_const
    ((band_stock_cont cut w).mono sub)
  refine ⟨pos,(div_le_iff₀' hk).mp big,window,r,mem,before,?_,S,closed,fun _ h => h.1,many,?_⟩
  · linarith only [low]
  intro s hit
  have hl : 0 ≤ L := mul_nonneg ha.le (Real.sqrt_nonneg _)
  have cap := band_ramp_cap hl H
  have hw := band_ramp_weight L H
  have hr := sub hit.1
  constructor
  · have lower : c*P ≤ viscRate (2^i) (u i) s := by
      refine hit.2.trans ?_
      refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (hw.nonneg k) (cap k) 2) (sq_nonneg _)
    linarith only [lower]
  intro h hh gap z hz
  have start : 0 ≤ z ∧ z ≤ s ∧ bandStock (2^i) (u i) w z ≤ c*P/4 := by
    rcases hz with rfl | rfl
    · refine ⟨le_rfl,hr.1,(band_ramp_initial cut data hl H).trans ?_⟩
      rw [div_le_iff₀ hc] at init
      linarith only [init]
    refine ⟨(sub_nonneg.mpr window).trans mem.1,before.trans hit.1.1, le_trans ?_ low⟩
    refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (hw.nonneg k) (cap k) 2) (sq_nonneg _)
  have estimate := neighbour_interval rule cut data (by positivity) start.1 start.2.1 hr.2
    hh w hw cap (show 0 < c/16 by positivity) he.le he1 price
  have loss := (sub_le_self (bandLoss (2^i) (u i) w s)
    (band_loss_nonneg (2^i) (u i) w start.1)).trans (band_loss_le_drain cut hr hw cap)
  refine surplus_algebra hc hit.2 start.2.2 loss ?_ estimate
  linarith only [mul_le_mul_of_nonneg_left gap (show 0 ≤ mass Z^4 by positivity),
    mul_le_mul_of_nonneg_right budget pos'.le]

/-- Drop the enstrophy readings to obtain the signed surplus statement. -/
theorem first_jump_burst (cubic : CubicBarrier) (rule : NeighbourRule)
    (bad : ¬ Tendsto (transferFraction u (firstObstruction Z)) atTop (nhds 1)) :
    ∃ a b η κ γ K : ℝ, 0 < a ∧ 0 < b ∧ 0 < η ∧ 0 < κ ∧ 0 < γ ∧ 0 < K ∧
      ∃ᶠ n in atTop,
      let P := farDrain (2^n) (u n) (firstObstruction Z)
      let w := bandRamp (a * Real.sqrt P) (b * P)
      0 < P ∧ 1 ≤ κ*P ∧ K/P ≤ firstObstruction Z ∧
      ∃ r ∈ Icc (firstObstruction Z - K/P) (firstObstruction Z - K/(2*P)),
        r ≤ firstObstruction Z - P⁻¹ ^ 2 ∧
        ∃ S : Set ℝ, IsClosed S ∧ S ⊆ Icc (firstObstruction Z - P⁻¹ ^ 2) (firstObstruction Z) ∧
          P⁻¹ ^ 2 / 2 ≤ volume.real S ∧ ∀ s ∈ S, ∀ h : ℝ, 1 ≤ h → h^3 ≤ κ*P →
            ∀ z : ℝ, z = 0 ∨ z = r →
              bandLoss (2^n) (u n) w s - bandLoss (2^n) (u n) w z + γ*P ≤
              jumpWork (2^n) (u n) w h η s - jumpWork (2^n) (u n) w h η z := by
  obtain ⟨a,b,η,κ,γ,K,ha,hb,he,hk,hg,hK,often⟩ :=
    first_jump_burst_levels cuts data ht fail cubic rule bad
  refine ⟨a,b,η,κ,γ,K,ha,hb,he,hk,hg,hK,often.mono ?_⟩
  rintro i ⟨pos,big,fit,r,early,before,_,S,closed,sub,many,all⟩
  exact ⟨pos,big,fit,r,early,before,S,closed,sub,many,fun s hs => (all s hs).2⟩

/-- The same excess measured from the initial datum. -/
theorem first_jump_surplus (cubic : CubicBarrier) (rule : NeighbourRule)
    (bad : ¬ Tendsto (transferFraction u (firstObstruction Z)) atTop (nhds 1)) :
    ∃ a b η κ γ : ℝ, 0 < a ∧ 0 < b ∧ 0 < η ∧ 0 < κ ∧ 0 < γ ∧ ∃ᶠ n in atTop,
      let P := farDrain (2^n) (u n) (firstObstruction Z)
      let w := bandRamp (a * Real.sqrt P) (b * P)
      0 < P ∧ 1 ≤ κ*P ∧ P⁻¹ ^ 2 ≤ firstObstruction Z ∧
        ∃ S : Set ℝ, IsClosed S ∧ S ⊆ Icc (firstObstruction Z - P⁻¹ ^ 2) (firstObstruction Z) ∧
          P⁻¹ ^ 2 / 2 ≤ volume.real S ∧ ∀ s ∈ S, ∀ h : ℝ, 1 ≤ h → h^3 ≤ κ*P →
            bandLoss (2^n) (u n) w s + γ*P ≤ jumpWork (2^n) (u n) w h η s := by
  obtain ⟨a,b,η,κ,γ,K,ha,hb,he,hk,hg,_,often⟩ :=
    first_jump_burst cuts data ht fail cubic rule bad
  refine ⟨a,b,η,κ,γ,ha,hb,he,hk,hg,often.mono ?_⟩
  rintro i ⟨pos,big,fit,r,mem,before,S,closed,sub,many,all⟩
  have ok := ((sub_nonneg.mpr fit).trans mem.1).trans before
  refine ⟨pos,big,sub_nonneg.mp ok,S,closed,sub,many,?_⟩
  intro s hs h hh gap
  simpa only [bandLoss,jumpWork,intervalIntegral.integral_same,sub_zero] using
    all s hs h hh gap 0 (Or.inl rfl)

end PeriodicFlow
