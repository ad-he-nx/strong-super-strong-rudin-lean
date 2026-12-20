module

public import RudinABC.Statements
public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.Data.Int.GCD
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! The sole normalization lemma needed by the integer span proofs.
First cancel the square factor in the root. The remaining squarefree
factor is radical, so it too must divide the root. -/

@[expose] public section

namespace RudinABC

theorem isSquare_sq_mul_squarefree_iff {b g : ℕ} (hb : 0 < b)
    (hg : Squarefree g) (u : ℤ) :
    IsSquare ((b : ℤ)^2 * (g : ℤ) * u) ↔ ∃ v : ℤ, u = (g : ℤ) * v^2 := by
  have free : Squarefree (g : ℤ) := Int.squarefree_natCast.mpr hg
  have bn : (b : ℤ) ≠ 0 := by omega
  constructor
  · rintro ⟨x, e⟩
    rw [← sq, mul_assoc] at e
    have root : (b : ℤ) ∣ x :=
      (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp
        ⟨_, e.symm⟩
    obtain ⟨y, rfl⟩ := root
    rw [mul_pow] at e
    have f := mul_left_cancel₀ (pow_ne_zero 2 bn) e
    obtain ⟨v, h⟩ := (free.dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp ⟨u, f.symm⟩
    refine ⟨v, mul_left_cancel₀ free.ne_zero ?_⟩
    rw [f, h]
    ring
  · rintro ⟨v, rfl⟩
    exact ⟨b * (g : ℤ) * v, by ring⟩

end RudinABC
