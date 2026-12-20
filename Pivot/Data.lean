module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Factorization.Basic

@[expose] public section

set_option autoImplicit false
namespace RudinPivot

structure Data (q L : ℕ) where
  b : ℕ
  x : Fin 4 → ℕ
  D : Fin 4 → ℤ
  wide : 4 ≤ L
  step : 0 < q
  pos : 0 < b
  sizes : q < b^2
  cop : Nat.Coprime q b
  parity : 2 * (b.factorization 2 : ℝ) * Real.log 2 ≤ Real.log (L : ℝ)
  roots : ∀ i, 0 < x i
  eqn : ∀ i, (x i : ℤ)^2 + (q : ℤ) * D i = (b : ℤ)^2
  nz : ∀ i, D i ≠ 0
  small : ∀ i, (D i).natAbs ≤ L
  distinct : Function.Injective D
  sep : ∀ i j, (D i - D j).natAbs ≤ L
  large : ∀ i j, i ≠ j → x i ≤ b ∨ x j ≤ b

end RudinPivot
