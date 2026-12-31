import PeriodicFlow.LogPackProfile
import PeriodicFlow.SimilarityLimit

/-! The measured cost of the physical solution. The proof constructs
Galerkin paths internally. It needs no smoothness at the endpoint. -/
noncomputable section
namespace PeriodicFlow
open Filter Set Topology

def packCost (v : ℝ → Wind) (H a b : ℝ) :=
  ∫ t in a..b, triadPrefix H (fun x => inverseWeight (coefficient (v x))) H t

private theorem pack_target {A B : ℝ} {cost : ℝ → ℝ} (cap : ∀ H : ℝ, 1 ≤ H → cost H ≤ B) :
    ∃ H : ℝ, 1 ≤ H ∧ A + 500 * cost H < Real.log H := by
  let a := A + 500*B
  let H := max 1 (Real.exp (a+1))
  have hh : 1 ≤ H := le_max_left _ _
  have large := Real.log_le_log (Real.exp_pos (a+1)) (show Real.exp (a+1) ≤ H from le_max_right _ _)
  rw [Real.log_exp] at large
  unfold a at large
  exact ⟨H,hh,by linarith only [large,cap H hh]⟩

variable {Z : Spectrum} {T : ℝ} {v : ℝ → Wind} (data : PhysicalData Z) (ht : 0 < T)
    (slabs : ∀ R : ℝ, 0 < R → R < T → ∃ S > R, ∃ p, LogSlab (field Z) S v p)
include data ht slabs

theorem pack_physical_log (fail : ¬ LogRegular Z T) (rule : LogPackRule) (absorb : TriadAbsorbRule)
    {H : ℝ} (hh : 1 ≤ H) :
    Real.log H ≤ packStart (mass (velocity frequency Z)^2) + 500 * packCost v H 0 T := by
  choose u f cuts using fun n : ℕ => log_exists (N := (2:ℝ)^n) data (by positivity) ht.le
  have lim := similarity_limit cuts data ht slabs hh (left_mem_Icc.mpr ht.le)
  exact ge_of_tendsto ((lim.const_mul 500).const_add _)
    (pack_observed_log cuts data ht fail rule absorb H (zero_lt_one.trans_le hh))

theorem pack_physical_late (fail : ¬ LogRegular Z T) (rule : LogPackRule) (absorb : TriadAbsorbRule)
    {U : ℝ} (hu : 0 < U) (before : U < T) :
    ∃ C : ℝ, ∀ H : ℝ, 1 ≤ H → Real.log H / 500 - C ≤ packCost v H U T := by
  choose u f cuts using fun n : ℕ => log_exists (N := (2:ℝ)^n) data (by positivity) ht.le
  obtain ⟨pos,last,spec⟩ := first_obstruction_spec cuts data ht fail
  have eq : firstObstruction Z = T := by
    refine le_antisymm last (le_of_not_gt fun h => ?_)
    obtain ⟨S,hs,p,slab⟩ := slabs _ pos h
    exact (lt_irrefl _) ((spec _).mp ⟨S,hs,v,p,slab⟩)
  have late := pack_late_log cuts data ht fail hu (before.trans_eq eq.symm) rule absorb
  rw [eq] at late
  obtain ⟨C,work⟩ := late
  exact ⟨C,fun H hh => ge_of_tendsto (similarity_limit cuts data ht slabs hh ⟨hu.le,before.le⟩)
    (work H (zero_lt_one.trans_le hh))⟩

theorem pack_physical_bound (rule : LogPackRule) (absorb : TriadAbsorbRule) :
    LogRegular Z T ↔ ∃ C : ℝ, ∀ H : ℝ, 1 ≤ H → packCost v H 0 T ≤ C := by
  constructor
  · intro reg
    choose u f cuts using fun n : ℕ => log_exists (N := (2:ℝ)^n) data (by positivity) ht.le
    obtain ⟨C,cap⟩ := pack_regular_bound cuts data ht reg
    refine ⟨C,fun H hh => le_of_tendsto
      (similarity_limit cuts data ht slabs hh (left_mem_Icc.mpr ht.le)) ?_⟩
    have large := (tendsto_pow_atTop_atTop_of_one_lt
      (by norm_num : (1:ℝ) < 2)).eventually (eventually_ge_atTop H)
    filter_upwards [large,cap] with n hn bound
    exact bound H hn
  rintro ⟨C,cap⟩
  by_contra fail
  obtain ⟨H,hh,pass⟩ := pack_target (A := packStart (mass (velocity frequency Z)^2))
    (cost := fun H => packCost v H 0 T) cap
  exact pass.not_ge (pack_physical_log data ht slabs fail rule absorb hh)

theorem pack_physical_single (rule : LogPackRule) (absorb : TriadAbsorbRule) :
    LogRegular Z T ↔ ∃ H : ℝ, 1 ≤ H ∧
      packStart (mass (velocity frequency Z)^2) + 500 * packCost v H 0 T < Real.log H := by
  constructor
  · intro reg
    obtain ⟨C,cap⟩ := (pack_physical_bound data ht slabs rule absorb).mp reg
    exact pack_target (cost := fun H => packCost v H 0 T) cap
  rintro ⟨H,hh,good⟩
  by_contra fail
  exact good.not_ge (pack_physical_log data ht slabs fail rule absorb hh)

theorem pack_physical_profile (fail : ¬ LogRegular Z T) (rule : LogPackRule) (absorb : TriadAbsorbRule)
    {C H : ℝ} (hc : 0 ≤ C) (rate : PackProfile Z T C) (hh : 1 ≤ H) (fit : 1/H^4 < T) :
    Real.log H ≤ packStart (mass (velocity frequency Z)^2) + 500 * packCost v H 0 T ∧
    packCost v H 0 T ≤ 500*C*(Real.log T + 4*Real.log H) + 125*mass Z^4 := by
  refine ⟨pack_physical_log data ht slabs fail rule absorb hh,?_⟩
  choose u f cuts using fun n : ℕ => log_exists (N := (2:ℝ)^n) data (by positivity) ht.le
  have lim := similarity_limit cuts data ht slabs hh (left_mem_Icc.mpr ht.le)
  have right : Tendsto (fun ε : ℝ => 500*(C+ε)*(Real.log T + 4*Real.log H) + 125*mass Z^4)
      (𝓝[>] 0) (𝓝 (500*C*(Real.log T + 4*Real.log H) + 125*mass Z^4)) := by
    have cont : Continuous (fun ε : ℝ =>
        500*(C+ε)*(Real.log T + 4*Real.log H) + 125*mass Z^4) := by fun_prop
    simpa using cont.continuousWithinAt (x := 0) (s := Ioi 0) |>.tendsto
  refine ge_of_tendsto right ?_
  filter_upwards [self_mem_nhdsWithin] with ε he
  exact le_of_tendsto lim
    ((pack_two_sided cuts data ht fail hc rate rule absorb (show 0 < ε from he) hh fit).mono
      fun _ h => h.2)

end PeriodicFlow
