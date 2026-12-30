import PeriodicFlow
import PeriodicFlow.CoarseLawTest
import PeriodicFlow.CrowdActiveTest
import PeriodicFlow.CrowdBarrierTest
import PeriodicFlow.CrowdBestTest
import PeriodicFlow.CrowdBudgetTest
import PeriodicFlow.CrowdCalmTest
import PeriodicFlow.CrowdChargeTest
import PeriodicFlow.CrowdConcentrationTest
import PeriodicFlow.CrowdCostTest
import PeriodicFlow.CrowdCriterionTest
import PeriodicFlow.CrowdExcessTest
import PeriodicFlow.CrowdGrowthTest
import PeriodicFlow.CrowdLateTest
import PeriodicFlow.CrowdLedgerTest
import PeriodicFlow.CrowdLogTest
import PeriodicFlow.CrowdObstructionTest
import PeriodicFlow.CrowdRateTest
import PeriodicFlow.CrowdRemoteTest
import PeriodicFlow.CrowdSmoothTest
import PeriodicFlow.CrowdStockTest
import PeriodicFlow.CrowdWeakTest
import PeriodicFlow.CrowdWorkTest
import PeriodicFlow.CrowdedTransfersNotebookTest
import PeriodicFlow.ExactEstimatorTest
import PeriodicFlow.FullLawTest
import PeriodicFlow.FullPhysicalTest
import PeriodicFlow.FullRadiusTest
import PeriodicFlow.OctaveStaircaseNotebookTest
import PeriodicFlow.OrderGainTest
import PeriodicFlow.OrderGapNotebookTest
import PeriodicFlow.ThreeWavesNotebookTest
import PeriodicFlow.TransferFractionTest
import PeriodicFlow.TransferRatioNotebookTest
import PeriodicFlow.TriadAggregateLawTest
import PeriodicFlow.TriadAggregatePhysicalTest
import PeriodicFlow.TriadAggregateTest
import PeriodicFlow.TriadChainCostTest
import PeriodicFlow.TriadChainSignTest
import PeriodicFlow.TriadChainTest
import PeriodicFlow.TriadComparableTest
import PeriodicFlow.TriadCrossingTest
import PeriodicFlow.TriadDirectionTest
import PeriodicFlow.TriadDurationModeTest
import PeriodicFlow.TriadDurationPairTest
import PeriodicFlow.TriadDurationTest
import PeriodicFlow.TriadFixedStepTest
import PeriodicFlow.TriadMatchingLawTest
import PeriodicFlow.TriadMatchingTest
import PeriodicFlow.TriadScaleDurationTest
import PeriodicFlow.TriadShapeTest
import PeriodicFlow.TriadSharingTest
import PeriodicFlow.TriadStairBoundTest
import PeriodicFlow.TriadStairLawTest
import PeriodicFlow.TriadStairTest
import PeriodicFlow.TriadStairTimeTest
import PeriodicFlow.TriadStairWorkTest

open PeriodicFlow

example (w : Wind) (hw : SpatialPerturbation (3/16) w) :
    NoBlowup (field (multiCenter 3) + w) := multi_family 3 w hw

example (N : Nat) (w : Wind) (hw : SpatialPerturbation (3/16) w) :
    NoBlowup (field (multiCenter (3*N)) + w) := multi_family (3*N) w hw

example : mass (inverseWeight (multiCenter 3)) = 2 * Real.sqrt 3 := by
  simpa using multi_mass 3

example :
    let k := axisKey 0 1 + axisKey 1 32
    multiCenter 3 k = 0 ∧ flux refDirection (multiCenter 3) k ≠ 0 := by
  simpa using multi_first (N := 3) (by decide)

example : mass (inverseWeight (multiCenter 300)) =
    10 * mass (inverseWeight (multiCenter 3)) := multi_tenfold

example (n : ℕ) {Y P : Spectrum} (hy : PhysicalData Y) (hp : PhysicalData P)
    (near : mass (inverseWeight Y - inverseWeight (multiCenter (3*n))) ≤ 3/16)
    (simple : ¬ FullSpan P ∨ ∃ d : ℝ, ∀ k, P k ≠ 0 → frequency k ^ 2 = d) :
    2 * Real.sqrt (3*(n:ℝ))/3 - 3/16 ≤ mass (inverseWeight Y - inverseWeight P) :=
  multi_family_distance n hy hp near simple
