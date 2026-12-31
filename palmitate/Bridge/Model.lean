module

public import Bridge.Columns

/-!
The 79 phospholipid-related columns of the palmitate model
(doi:10.6084/m9.figshare.27302661.v1). Each reversible binding column
is written as the difference of two irreversible rates. Fixed species
have no coordinate in a reaction's stoichiometric vector.
-/

@[expose] public section
noncomputable section
namespace Bridge
open Species Turnover

theorem dimension : Fintype.card Species = 69 := by decide

/-- A free acyl-ACP is consumed on binding. A fixed CoA is unchanged.
The 16u-CoA and 18u-CoA concentrations stay zero. -/
inductive Origin
  | carried (a : Species)
  | external
  | absent

namespace Origin

def substrates : Origin → List Species
  | carried a => [a]
  | _ => []

def returns : Origin → List Species
  | carried _ => [acp]
  | _ => []

def level (d : ℝ) (x : X) : Origin → ℝ
  | carried a => x a
  | external => d
  | absent => 0

end Origin

structure Site where
  src : Origin
  chain : Fin 4
  onRate : ℝ

open Origin

/-- Row order 16, 16u, 18, 18u. The last two complexes use CoA. -/
def siteB : Fin 6 → Site :=
  ![⟨carried a16, 0, 1000⟩, ⟨carried u16, 1, 50⟩, ⟨carried a18, 2, 1000⟩,
    ⟨carried u18, 3, 1000⟩, ⟨external, 0, 1000⟩, ⟨absent, 3, 1000⟩]

def kon : ℝ := 1004.6157902783951

/-- Column order 16, 16u, 18u, 20u. The last three complexes use CoA. -/
def siteC : Fin 7 → Site :=
  ![⟨carried a16, 0, kon * 0.05⟩, ⟨carried u16, 1, kon⟩, ⟨carried u18, 2, kon⟩,
    ⟨carried u20, 3, kon⟩, ⟨external, 0, kon * 0.05⟩, ⟨absent, 1, kon⟩, ⟨absent, 2, kon⟩]

def rowCol (i j : Fin 4) : Fin 16 := finProdFinEquiv (i, j)

def stock (x : X) := ∑ i, x (pl i)

def feedback (x : X) := kB * ki / (ki + stock x)

def conversion (x : X) (j : Fin 4) := kC * (x (lpa j) / (km + x (lpa j)))

def synthesis (x : X) (i : Fin 16) := vmax * (x (pa i) / (10 + x (pa i)))

def association (s : Site) (d : ℝ) (x : X) := s.onRate * level d x s.src

def bind (s : Site) (free occ : Species) (d : ℝ) : System :=
  fun w x =>
    step (free :: s.src.substrates) [occ] (fun y => association s d y * y free) w x +
    step [occ] (free :: s.src.substrates) (fun y => 100 * y occ) w x

def transferB (i : Fin 6) : System :=
  step [b i] (freeB :: lpa (siteB i).chain :: (siteB i).src.returns)
    (fun x => feedback x * x (b i))

def transferC (i : Fin 7) (j : Fin 4) : System :=
  step [c i, lpa j] (freeC :: pa (rowCol j (siteC i).chain) :: (siteC i).src.returns)
    (fun x => conversion x j * x (c i))

def makePL (i : Fin 16) : System :=
  step [pa i] [pl i] (fun x => synthesis x i)

def dilute (i : Fin 16) : System :=
  step [pl i] [] (fun x => growth * x (pl i))

/-- The parameter d is the concentration of fixed 16-CoA, in µM. -/
def downstream (d : ℝ) : System := fun w x =>
    (∑ i, bind (siteB i) freeB (b i) d w x) +
    (∑ i, bind (siteC i) freeC (c i) d w x) +
    (∑ i, transferB i w x) +
    (∑ i, ∑ j, transferC i j w x) +
    (∑ i, makePL i w x) +
    ∑ i, dilute i w x

/-- Exact printed particle counts divided by particles per micromole
in the fixed 1 L compartment. Every other dynamic concentration is zero. -/
def start : X
  | fabH => 32118084053333329 / 20073802533333333
  | fabB => 301107038000000000 / 60221407599999999
  | acp => 3011070380000000000 / 60221407599999999
  | freeB => eB
  | freeC => eC
  | _ => 0

theorem start_nonneg : 0 ≤ start := by
  intro i
  cases i <;> norm_num [start, eB, eC]

end Bridge
