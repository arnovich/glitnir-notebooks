module

public import Turnover.Comparison

/-! Simultaneous one-sided comparisons. Negative slopes of upper
bounds are allowed, as are simultaneous contacts. -/

@[expose] public section
noncomputable section
namespace Bridge
open Turnover Set Filter Topology


def FailsLeft (f : ℝ → ℝ) (t : ℝ) : Prop := ∀ᶠ u in 𝓝[<] t, f u < 0

theorem fails_left {T t : ℝ} {f : ℝ → ℝ}
    (ht : t ∈ Icc 0 T) (hp : 0 < t) (he : f t = 0)
    (hr : Rising (Icc 0 T) f t) : FailsLeft f t := by
  obtain ⟨d,hd,hpos⟩ := hr
  have hleft : Icc (0 : ℝ) T ∈ 𝓝[<] t :=
    mem_of_superset (Icc_mem_nhdsLT hp) (Icc_subset_Icc_right ht.2)
  have hs := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Iio).mp
    (hd.mono_of_mem_nhdsWithin hleft)
  unfold FailsLeft
  filter_upwards [hs.eventually (lt_mem_nhds hpos),self_mem_nhdsWithin] with u hu hut
  change 0 < slope f t u at hu
  rw [slope_def_field, he, sub_zero] at hu
  by_contra! h
  exact hu.not_ge (div_nonpos_of_nonneg_of_nonpos h (sub_nonpos.mpr (le_of_lt hut)))

theorem first_contact_left {ι : Type} [Finite ι] {T : ℝ} (f : ι → ℝ → ℝ)
    (hc : ∀ i, ContinuousOn (f i) (Icc 0 T))
    (h₀ : ∀ i, 0 < f i 0)
    (hd : ∀ t ∈ Icc 0 T, 0 < t → (∀ j, 0 ≤ f j t) →
      ∀ i, f i t = 0 → FailsLeft (f i) t) :
    ∀ t ∈ Icc 0 T, ∀ i, 0 < f i t := by
  intro t ht i
  by_contra! h
  let A (j : ι) := {u | u ∈ Icc (0 : ℝ) T ∧ f j u ≤ 0}
  have hclosed : IsClosed (⋃ j, A j) :=
    isClosed_iUnion_of_finite fun j => isClosed_Icc.isClosed_le (hc j) continuousOn_const
  have ha : t ∈ Icc 0 T ∩ ⋃ j, A j := ⟨ht, mem_iUnion.mpr ⟨i, ht, h⟩⟩
  obtain ⟨r, ⟨hr, hj⟩, hmin⟩ :=
    (isCompact_Icc.inter_right hclosed).exists_isMinOn ⟨t, ha⟩ continuousOn_id
  obtain ⟨j, _, hj⟩ := mem_iUnion.mp hj
  have hprev (k : ι) (u : ℝ) (hu : u ∈ Ico 0 r) : 0 < f k u := by
    by_contra! hf
    have hu' : u ∈ Icc 0 T := ⟨hu.1, hu.2.le.trans hr.2⟩
    exact (not_le.mpr hu.2) (isMinOn_iff.mp hmin u
      ⟨hu', mem_iUnion.mpr ⟨k, hu', hf⟩⟩)
  have hall (k : ι) : 0 ≤ f k r := by
    by_contra! hf
    obtain ⟨u, hu, he⟩ := intermediate_value_Ico' hr.1 ((hc k).mono (Icc_subset_Icc_right hr.2))
      (show 0 ∈ Ioc (f k r) (f k 0) from ⟨hf, (h₀ k).le⟩)
    exact (hprev k u hu).ne' he
  have he := le_antisymm hj (hall j)
  have hr0 : 0 < r := hr.1.lt_of_ne (by rintro rfl; exact (h₀ j).ne he.symm)
  obtain ⟨u, hu, he⟩ := ((show ∀ᶠ u in 𝓝[<] r, u ∈ Ico 0 r from
    Ico_mem_nhdsLT hr0).and (hd r hr hr0 hall j he)).exists
  exact he.not_ge (hprev j u hu).le

theorem first_contact {ι : Type} [Finite ι] {T : ℝ} (f : ι → ℝ → ℝ)
    (hc : ∀ i, ContinuousOn (f i) (Icc 0 T))
    (h₀ : ∀ i, 0 < f i 0)
    (hd : ∀ t ∈ Icc 0 T, (∀ j, 0 ≤ f j t) →
      ∀ i, f i t = 0 → Rising (Icc 0 T) (f i) t) :
    ∀ t ∈ Icc 0 T, ∀ i, 0 < f i t := by
  exact first_contact_left f hc h₀
    (fun t ht hp h i he => fails_left ht hp he (hd t ht h i he))

end Bridge
