module

public import Pivot.Total
public import OAI.NumberTheory.Beal.SpectralBound.Inequality
public import OAI.NumberTheory.Beal.Cyclic.LocalEstimate
public import OAI.NumberTheory.Beal.Cyclic.Bridge

@[expose] public section
set_option autoImplicit false

noncomputable section
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Beal.Cyclic.Fiber
open Real
open scoped Classical
namespace RudinPivot


theorem estimate {q L : ℕ} (D : Data q L) :
    0.011595 * log (q:ℝ) ≤ 7.725*log (L:ℝ) + 8 + max 9 (log (7*(L:ℝ))) :=
  D.estimate_of_global (global_of_spectral @Spectral.inequality localBridge)

end RudinPivot
