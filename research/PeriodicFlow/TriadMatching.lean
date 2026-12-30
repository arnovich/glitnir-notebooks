import PeriodicFlow.TriadAggregateLaw
import PeriodicFlow.TriadSharing

/-! A permutation of ordered edges counts every available capacity twice.
Take the larger geometric deduction inside each pair before summing.
This keeps any gain from matching without charging the same loss twice. -/
noncomputable section
namespace PeriodicFlow
open scoped InnerProductSpace

def triadEdges (H : ℝ) :=
  (log_finite H).toFinset ×ˢ (log_finite H).toFinset

structure TriadMatching (H : ℝ) where
  partner : Equiv.Perm (RefGrid × RefGrid)
  closed : ∀ a ∈ triadEdges H, partner a ∈ triadEdges H
  shared : ∀ a ∈ triadEdges H, a.1 - a.2 = (partner a).1 - (partner a).2

def triadSwap {H : ℝ} {a b : RefGrid × RefGrid}
    (ha : a ∈ triadEdges H) (hb : b ∈ triadEdges H) (same : a.1-a.2 = b.1-b.2) :
    TriadMatching H where
  partner := Equiv.swap a b
  closed := by
    intro x hx
    by_cases h : x = a
    · rwa [h,Equiv.swap_apply_left]
    by_cases g : x = b
    · rwa [g,Equiv.swap_apply_right]
    rwa [Equiv.swap_apply_of_ne_of_ne h g]
  shared := by
    intro x _
    by_cases h : x = a
    · rw [h,Equiv.swap_apply_left,same]
    by_cases g : x = b
    · rw [g,Equiv.swap_apply_right,same]
    rw [Equiv.swap_apply_of_ne_of_ne h g]

def triadEdgeLoss (K : ℝ) (v : Spectrum) (a : RefGrid × RefGrid) :=
  triadFraction a.1 a.2 / 32 * triadCapacity K v a.1 a.2

def triadMatchExtra (K : ℝ) (v : Spectrum) (a b : RefGrid × RefGrid) :=
  max 0 (min (triadCapacity K v a.1 a.2) (triadCapacity K v b.1 b.2) *
    (1 - ‖⟪triadDirection a.1 a.2, triadDirection b.1 b.2⟫_ℂ‖) / 2 -
    (triadEdgeLoss K v a + triadEdgeLoss K v b))

def triadMatchingCredit {H : ℝ} (P : TriadMatching H) (K : ℝ) (v : Spectrum) :=
  (∑ a ∈ triadEdges H, triadMatchExtra K v a (P.partner a)) / 2

theorem triad_matching_nonneg {H : ℝ} (P : TriadMatching H) (K : ℝ) (v : Spectrum) :
    0 ≤ triadMatchingCredit P K v :=
  div_nonneg (Finset.sum_nonneg fun _ _ => le_max_left _ _) (by norm_num)

private theorem edge_loss_bound (K : ℝ) (v : Spectrum) (a : RefGrid × RefGrid) :
    triadEdgeLoss K v a ≤ triadCapacity K v a.1 a.2 / 32 := by
  have bound := mul_le_mul_of_nonneg_right (triad_fraction_spec a.1 a.2).2.1
    (triad_capacity_nonneg K v a.1 a.2)
  unfold triadEdgeLoss
  linarith only [bound]

/-- Every selected edge with separated directions and capacities within a factor two
contributes a guaranteed gain, including the factor one half for double counting. -/
theorem triad_matching_gain {H : ℝ} (P : TriadMatching H) (K : ℝ) (v : Spectrum)
    (s : Finset (RefGrid × RefGrid)) (sub : s ⊆ triadEdges H)
    (sep : ∀ a ∈ s,
      ‖⟪triadDirection a.1 a.2, triadDirection (P.partner a).1 (P.partner a).2⟫_ℂ‖ ≤ 1/2)
    (balance : ∀ a ∈ s, let A := triadCapacity K v a.1 a.2
                        let B := triadCapacity K v (P.partner a).1 (P.partner a).2
                        A ≤ 2*B ∧ B ≤ 2*A) :
    5/64 * (∑ a ∈ s,
      min (triadCapacity K v a.1 a.2) (triadCapacity K v (P.partner a).1 (P.partner a).2)) ≤
      triadMatchingCredit P K v := by
  unfold triadMatchingCredit
  rw [Finset.mul_sum,Finset.sum_div]
  refine (Finset.sum_le_sum ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg sub fun _ _ _ =>
      div_nonneg (le_max_left _ _) (by norm_num))
  intro a ha
  let b := P.partner a
  let A := triadCapacity K v a.1 a.2
  let B := triadCapacity K v b.1 b.2
  let c := ‖⟪triadDirection a.1 a.2, triadDirection b.1 b.2⟫_ℂ‖
  have nn : 0 ≤ min A B := le_min (triad_capacity_nonneg _ _ _ _) (triad_capacity_nonneg _ _ _ _)
  have cut : c * min A B ≤ 1/2 * min A B := mul_le_mul_of_nonneg_right (sep a ha) nn
  obtain ⟨le,ge⟩ : A ≤ 2*B ∧ B ≤ 2*A := balance a ha
  have size : A + B ≤ 3 * min A B := by
    rcases le_total A B with h|h
    · rw [min_eq_left h]
      linarith only [ge]
    rw [min_eq_right h]
    linarith only [le]
  change 5/64 * min A B ≤ max 0
    (min A B * (1-c) / 2 - (triadEdgeLoss K v a + triadEdgeLoss K v b)) / 2
  have la : triadEdgeLoss K v a ≤ A/32 := edge_loss_bound K v a
  have lb : triadEdgeLoss K v b ≤ B/32 := edge_loss_bound K v b
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
  apply le_max_of_le_right
  linarith only [cut,size,la,lb]

private def work (K : ℝ) (v : Spectrum) (a : RefGrid × RefGrid) :=
  (signedWeight K a.1 - signedWeight K a.2) * triExchange v a.1 a.2

private theorem efficiency_cost (angle : SignedAngleRule) {v : Spectrum}
    (phys : PhysicalData v) (K : ℝ) (k q : RefGrid) :
    triadEfficiency K v k q ≤ 1 ∧
    triadCapacity K v k q * triadEfficiency K v k q = |work K v (k,q)| := by
  have bound : 2 * |work K v (k,q)| ≤ triadDenominator v k q :=
    signed_pair_bound angle phys K k q
  rcases (triad_denominator_nonneg v k q).eq_or_lt with hz | pos
  · have eq : |work K v (k,q)| = 0 := by linarith only [bound,hz,abs_nonneg (work K v (k,q))]
    simp [triadEfficiency,← hz,eq]
  refine ⟨(div_le_one pos).mpr bound,?_⟩
  by_cases same : signedWeight K k = signedWeight K q
  · simp [triad_capacity_zero same,work,same]
  rw [triadCapacity,ite_eq_right same]
  change triadDenominator v k q / 2 * (2 * |work K v (k,q)| / triadDenominator v k q) = _
  field_simp

theorem triad_partner_bound (angle : SignedAngleRule) (share : TriadSharingRule)
    {v : Spectrum} (phys : PhysicalData v) (K : ℝ) (k q l r : RefGrid) (same : k-q = l-r) :
    |(signedWeight K k - signedWeight K q) * triExchange v k q| +
    |(signedWeight K l - signedWeight K r) * triExchange v l r| +
    min (triadCapacity K v k q) (triadCapacity K v l r) *
      (1 - ‖⟪triadDirection k q, triadDirection l r⟫_ℂ‖) / 2 ≤
    triadCapacity K v k q + triadCapacity K v l r := by
  let A := triadCapacity K v k q
  let B := triadCapacity K v l r
  let x := triadEfficiency K v k q
  let y := triadEfficiency K v l r
  let c := ‖⟪triadDirection k q, triadDirection l r⟫_ℂ‖
  obtain ⟨hx,ex⟩ := efficiency_cost angle phys K k q
  obtain ⟨hy,ey⟩ := efficiency_cost angle phys K l r
  have squares : x^2 + y^2 ≤ 1+c := triad_sharing_bound angle share phys K k q l r same
  have loss : (1-c)/2 ≤ (1-x) + (1-y) := by
    linarith only [squares,sq_nonneg (1-x),sq_nonneg (1-y)]
  have nn : 0 ≤ min A B := le_min (triad_capacity_nonneg _ _ _ _) (triad_capacity_nonneg _ _ _ _)
  have pay := mul_le_mul_of_nonneg_left loss nn
  have left := mul_le_mul_of_nonneg_right (min_le_left A B) (sub_nonneg.mpr hx)
  have right := mul_le_mul_of_nonneg_right (min_le_right A B) (sub_nonneg.mpr hy)
  change |work K v (k,q)| + |work K v (l,r)| + min A B * (1-c) / 2 ≤ A+B
  rw [← ex,← ey]
  change A*x + B*y + min A B * (1-c) / 2 ≤ A+B
  change min A B * (1-x) ≤ A*(1-x) at left
  change min A B * (1-y) ≤ B*(1-y) at right
  linarith only [pay,left,right]

private def spare (K : ℝ) (v : Spectrum) (a : RefGrid × RefGrid) :=
  triadCapacity K v a.1 a.2 - triadEdgeLoss K v a - |work K v a|

private theorem spare_nonneg (comp : TriadComparableRule) {v : Spectrum}
    (phys : PhysicalData v) (K : ℝ) (a : RefGrid × RefGrid) : 0 ≤ spare K v a := by
  unfold spare triadEdgeLoss work
  by_cases same : signedWeight K a.1 = signedWeight K a.2
  · simp [triad_capacity_zero same,same]
  obtain ⟨pos,one,ok⟩ := triad_fraction_spec a.1 a.2
  rw [triadCapacity,ite_eq_right same]
  linarith only [triad_comparable_bound comp phys K a.1 a.2 pos one ok]

private theorem extra_bound (angle : SignedAngleRule) (share : TriadSharingRule)
    (comp : TriadComparableRule) {v : Spectrum} (phys : PhysicalData v)
    (K : ℝ) (a b : RefGrid × RefGrid) (same : a.1-a.2 = b.1-b.2) :
    triadMatchExtra K v a b ≤ spare K v a + spare K v b := by
  refine max_le (add_nonneg (spare_nonneg comp phys K a) (spare_nonneg comp phys K b)) ?_
  unfold spare work
  linarith only [triad_partner_bound angle share phys K a.1 a.2 b.1 b.2 same]

private theorem perm_sum {H : ℝ} (P : TriadMatching H) (f : RefGrid × RefGrid → ℝ) :
    (∑ a ∈ triadEdges H, f (P.partner a)) = ∑ a ∈ triadEdges H, f a := by
  have perm : (triadEdges H).image P.partner = triadEdges H := by
    apply Finset.eq_of_subset_of_card_le
    · exact Finset.image_subset_iff.mpr P.closed
    rw [Finset.card_image_of_injective _ P.partner.injective]
  rw [← Finset.sum_image P.partner.injective.injOn,perm]

private theorem abs_work (x : ℝ) : |x| = x + 2 * max 0 (-x) := by
  rcases le_total 0 x with pos|neg
  · rw [abs_of_nonneg pos,max_eq_left (neg_nonpos.mpr pos),mul_zero,add_zero]
  rw [abs_of_nonpos neg,max_eq_right (neg_nonneg.mpr neg)]
  ring

theorem triad_matching_bound (angle : SignedAngleRule) (share : TriadSharingRule)
    (comp : TriadComparableRule) {v : Spectrum} (phys : PhysicalData v) {H : ℝ}
    (P : TriadMatching H) (K : ℝ) :
    signedExchange H K v + triadPenalty H K v + triadMatchingCredit P K v +
      2 * triadReverse H K v ≤ triadTotal H K v := by
  have all := Finset.sum_le_sum fun a (ha : a ∈ triadEdges H) =>
    extra_bound angle share comp phys K a (P.partner a) (P.shared a ha)
  rw [Finset.sum_add_distrib,perm_sum] at all
  have credit : triadMatchingCredit P K v ≤ ∑ a ∈ triadEdges H, spare K v a := by
    unfold triadMatchingCredit
    linarith only [all]
  simp only [triadEdges,Finset.sum_product,spare,triadEdgeLoss,abs_work,work,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at credit
  unfold signedExchange triadPenalty triadReverse triadTotal
  linarith only [credit]

end PeriodicFlow
