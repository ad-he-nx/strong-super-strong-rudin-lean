module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section

/-! The split integral cubic used in the finite quartet test. -/

set_option autoImplicit false
noncomputable section

namespace RudinEC
open WeierstrassCurve

def E (U V : ℤ) : WeierstrassCurve.Affine ℚ :=
  ⟨0,(U : ℚ) + V,0,(U : ℚ) * V,0⟩

variable {U V : ℤ}

theorem elliptic (pos : 0 < U) (lt : U < V) : (E U V).IsElliptic := by
  have a : (0:ℚ) < U := by exact_mod_cast pos
  have b : (U:ℚ) < V := by exact_mod_cast lt
  have c := lt_trans a b
  have d : (E U V).Δ = 16 * (U:ℚ)^2 * V^2 * ((V:ℚ)-U)^2 := by
    simp only [E, Δ, b₂, b₄, b₆, b₈]
    ring
  have e := sub_pos.mpr b
  refine ⟨isUnit_iff_ne_zero.mpr ?_⟩
  rw [d]
  positivity

lemma equation (x y : ℚ) :
    (E U V).Equation x y ↔ y^2 = x*(x+U)*(x+V) := by
  rw [Affine.equation_iff]
  simp only [E, zero_mul, add_zero]
  ring_nf

lemma nonsing [(E U V).IsElliptic] (x y : ℚ) :
    (E U V).Nonsingular x y ↔ y^2 = x*(x+U)*(x+V) := by
  rw [← Affine.equation_iff_nonsingular, equation]

def X (P : (E U V).Point) : ℤ :=
  if P.xRep 1 = 0 then 1 else (P.xRep 0).num

def Z (P : (E U V).Point) : ℤ :=
  if P.xRep 1 = 0 then 0 else (P.xRep 0).den

/-- A nonzero homogeneous representative of the abscissa. -/
def Rep (P : (E U V).Point) (a b : ℤ) : Prop :=
  ∃ t : ℚ, t ≠ 0 ∧ (a:ℚ) = t * P.xRep 0 ∧ (b:ℚ) = t * P.xRep 1

@[simp] theorem X_zero : X (0 : (E U V).Point) = 1 := by simp [X]
@[simp] theorem Z_zero : Z (0 : (E U V).Point) = 0 := by simp [Z]

@[simp] theorem X_some {x y : ℚ} (h : (E U V).Nonsingular x y) :
    X (Affine.Point.some x y h) = x.num := by simp [X]
@[simp] theorem Z_some {x y : ℚ} (h : (E U V).Nonsingular x y) :
    Z (Affine.Point.some x y h) = x.den := by simp [Z]

theorem rep (P : (E U V).Point) : Rep P (X P) (Z P) := by
  match P with
  | 0 => exact ⟨1,one_ne_zero,by simp,by simp⟩
  | .some x y h =>
    refine ⟨x.den, by exact_mod_cast x.den_ne_zero, ?_, by simp⟩
    simp only [X_some, Affine.Point.xRep_some, Matrix.cons_val_zero]
    rw [mul_comm, ← div_eq_iff (by exact_mod_cast x.den_ne_zero : (x.den:ℚ) ≠ 0)]
    exact x.num_div_den

theorem cross {P : (E U V).Point} {a b c d : ℤ}
    (r : Rep P a b) (s : Rep P c d) : a*d = b*c := by
  obtain ⟨t,_,ra,rb⟩ := r
  obtain ⟨u,_,rc,rd⟩ := s
  have e : (a:ℚ)*d = (b:ℚ)*c := by rw [ra,rb,rc,rd]; ring
  exact_mod_cast e

end RudinEC
