module

public import Pivot.WindowBenchmark
public import Pivot.SmallQuartet

@[expose] public section

/-!
A translated, possibly reflected dense hit list in the coordinates of
an integer quartet. The per-shape exclusion covers both signs of F.q.
-/
set_option autoImplicit false
namespace RudinSmall

structure Dense (F : RudinEC.Quad) (K : ℕ) (j : Fin K → ℤ) : Prop where
  many : 5 ≤ K
  few : K ≤ 12
  mono : StrictMono j
  hit : ∀ i, IsSquare (F.r^2+j i*F.q)
  lo : ∀ i, F.h*F.d-50 ≤ j i
  hi : ∀ i, j i ≤ 50
  span : ∀ i k, j i - j k < (RudinWindow.t K : ℤ)
  zero : ∃ i, j i = 0
  atB : ∃ i, j i = F.h*F.b
  atC : ∃ i, j i = F.h*F.c
  atD : ∃ i, j i = F.h*F.d

def Excluded (b c d h : ℕ) : Prop :=
  ∀ F : RudinEC.Quad, F.b = (b : ℤ) → F.c = (c : ℤ) → F.d = (d : ℤ) → F.h = (h : ℤ) →
    ∀ (K : ℕ) (j : Fin K → ℤ), Dense F K j → False

end RudinSmall
