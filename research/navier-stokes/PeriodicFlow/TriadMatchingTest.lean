import PeriodicFlow.TriadMatching
open PeriodicFlow
open scoped InnerProductSpace

variable {v : Spectrum} {H K : ℝ} {a b : RefGrid × RefGrid}

example (phys : PhysicalData v) (k q l r : RefGrid) (same : k-q = l-r) :
    |(signedWeight K k - signedWeight K q) * triExchange v k q| +
    |(signedWeight K l - signedWeight K r) * triExchange v l r| +
    min (triadCapacity K v k q) (triadCapacity K v l r) *
      (1 - ‖⟪triadDirection k q, triadDirection l r⟫_ℂ‖) / 2 ≤
    triadCapacity K v k q + triadCapacity K v l r :=
  triad_partner_bound signed_angle_rule triad_sharing_rule phys K k q l r same

example (ha : a ∈ triadEdges H) (hb : b ∈ triadEdges H) (same : a.1-a.2 = b.1-b.2) :
    (triadSwap ha hb same).partner a = b :=
  Equiv.swap_apply_left a b

example (P : TriadMatching H) : 0 ≤ triadMatchingCredit P K v :=
  triad_matching_nonneg P K v

example (P : TriadMatching H) (phys : PhysicalData v) :
    signedExchange H K v + triadPenalty H K v + triadMatchingCredit P K v +
      2 * triadReverse H K v ≤ triadTotal H K v :=
  triad_matching_bound signed_angle_rule triad_sharing_rule triad_comparable_rule phys P K

example (P : TriadMatching H) (s : Finset (RefGrid × RefGrid)) (sub : s ⊆ triadEdges H)
    (sep : ∀ a ∈ s,
      ‖⟪triadDirection a.1 a.2, triadDirection (P.partner a).1 (P.partner a).2⟫_ℂ‖ ≤ 1/2)
    (balance : ∀ a ∈ s, let A := triadCapacity K v a.1 a.2
                        let B := triadCapacity K v (P.partner a).1 (P.partner a).2
                        A ≤ 2*B ∧ B ≤ 2*A) :
    5/64 * (∑ a ∈ s,
      min (triadCapacity K v a.1 a.2) (triadCapacity K v (P.partner a).1 (P.partner a).2)) ≤
      triadMatchingCredit P K v :=
  triad_matching_gain P K v s sub sep balance

#print axioms triad_matching_gain
#print axioms triad_partner_bound
#print axioms triad_matching_nonneg
#print axioms triad_matching_bound
