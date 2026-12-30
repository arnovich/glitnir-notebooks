import PeriodicFlow.LocalSpectrum

/-! Fourier coefficients of uⱼ u and the divergence of u ⊗ u, before projection. -/
noncomputable section
namespace PeriodicFlow

def productMode (a : RefGrid → RefSpace) (j : Fin 3) (k : RefGrid) : RefSpace :=
  ∑' p, a p j • a (k-p)

def transport (a : RefGrid → RefSpace) (k : RefGrid) : RefSpace :=
  ∑ j : Fin 3, (Complex.I * (k j : ℂ)) • productMode a j k

end PeriodicFlow
