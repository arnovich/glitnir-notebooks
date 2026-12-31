module

public import Bridge.Join
public import Bridge.Contact

/-! Piecewise comparisons at a first contact. The inventory may move
in either direction or oscillate at the join. -/
@[expose] public section
noncomputable section
namespace Bridge
open Turnover Set Filter Topology

variable {f g x l r : ℝ → ℝ} {a d t T k : ℝ}

theorem left_tendsto (ht : t ∈ Icc 0 T) (hp : 0 < t)
    (hx : ContinuousWithinAt x (Icc 0 T) t) : Tendsto x (𝓝[<] t) (𝓝 (x t)) := by
  have hleft : Icc (0 : ℝ) T ∈ 𝓝[<] t :=
    mem_of_superset (Icc_mem_nhdsLT hp) (Icc_subset_Icc_right ht.2)
  exact hx.mono_of_mem_nhdsWithin hleft

theorem fails_across (hx : Tendsto x (𝓝[<] t) (𝓝 (x t)))
    (hl : x t ≤ a → FailsLeft (fun u => f u - l (x u)) t)
    (hr : a ≤ x t → FailsLeft (fun u => f u - r (x u)) t) :
    FailsLeft (fun u => f u - (if x u ≤ a then l (x u) else r (x u))) t := by
  unfold FailsLeft at *
  rcases lt_trichotomy (x t) a with h | h | h
  · filter_upwards [hx.eventually (gt_mem_nhds h),hl h.le] with u hu he
    rwa [ite_eq_left (show x u ≤ a from le_of_lt hu)]
  · filter_upwards [hl h.le,hr h.ge] with u hu he
    split <;> assumption
  · filter_upwards [hx.eventually (lt_mem_nhds h),hr h.le] with u hu he
    rwa [ite_eq_right (show ¬ x u ≤ a from not_le.mpr hu)]

theorem fails_branch (ht : t ∈ Icc 0 T) (hp : 0 < t)
    (hf : HasDerivWithinAt f a (Icc 0 T) t)
    (hx : HasDerivWithinAt x d (Icc 0 T) t)
    (hg : HasDerivAt g k (x t))
    (hr : k * d < a) (he : f t = g (x t)) :
    FailsLeft (fun u => f u - g (x u)) t :=
  fails_left ht hp (sub_eq_zero.mpr he)
    ⟨_, hf.sub (hg.comp_hasDerivWithinAt t hx), sub_pos.mpr hr⟩

end Bridge
