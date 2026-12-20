module

public import Pivot.Total
public import Pivot.WindowAverage

@[expose] public section

/-!
Shared interfaces for the averaged sixth-root transfer. The input triangles
and slots are those of the original pivot proof. The local upper bound is
on the chosen net score of a sign, before summing over signs.
-/
set_option autoImplicit false
noncomputable section
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open Real RudinPivot
open scoped Classical

namespace RudinMean

variable {q L : ℕ}

def α : ℝ := 0.511595
def E : ℝ := 2.020 + 2 * log 2
def penalty : ℝ := 3 - α - 4/3

def g (D : Data q L) (p : Nat.Primes) : ℝ :=
  0.02319 * D.e p - α * D.R p - D.G p / 3 - (if p.val = 2 then penalty else 0)

def shape (D : Data q L) : Prop :=
  D.D 0 > D.D 1 ∧ D.D 1 > D.D 2 ∧ D.D 2 > 0 ∧ D.D 3 < 0

def S (D : Data q L) : ℝ :=
  (D.D 0 : ℝ) + (D.D 1 : ℝ) - (D.D 3 : ℝ)

def T (D : Data q L) (d : Idx → Qbar) (s : Sign) : Tri :=
  D.row (flip d s)

def F (σ : Qbar →+* ℂ) (z : Tri) : ℝ :=
  log (sqrt ‖σ z.u‖ + sqrt ‖σ z.v‖) -
    (log ‖σ z.u‖ + log ‖σ z.v‖ + log ‖σ z.t‖) / 6

def LocalOK (D : Data q L) : Prop :=
  ∀ (p : Nat.Primes) (u : Idx → Ext p), D.Roots u →
    ∃ f : Sign → ℝ, (∀ s, D.Score (flip u s) (f s) ∧
      f s ≤ 0.01546 * D.w (flip u s)) ∧ 16 * g D p ≤ ∑ s, f s

def ArchOK (D : Data q L) (d : Idx → Qbar) (A : ℝ) : Prop :=
  ∀ (σ : Qbar →+* ℂ) (k : Fin 3), (∑ s : Sign, F σ ((T D d s).rot k)) ≤ 16 * A

def BridgeGoal (D : Data q L) : Prop :=
  ∀ (d : Idx → Qbar) (A : ℝ), D.Roots d → LocalOK D → ArchOK D d A →
    0.02319 * log (D.b : ℝ) - α * D.logB - D.logC / 3 - penalty * log 2 ≤ A + E

def LocalGoal (D : Data q L) : Prop :=
  Odd D.b → LocalOK D

def ArchGoal (D : Data q L) : Prop :=
  shape D → ∀ d : Idx → Qbar, D.Roots d →
    ArchOK D d (log 2 + log (S D / 2) / 2 - D.logC / 12)

end RudinMean
