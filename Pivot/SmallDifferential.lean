module

public import Pivot.SmallCurve
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.AddSubMap
public import Mathlib.RingTheory.Coprime.Lemmas

@[expose] public section

/-!
Differential addition formulas, including exceptional pairs. The
homogeneous identity is Stoll's addSubMap theorem over ℚ. No hypothesis
on reduction modulo a prime enters this step.
-/

set_option autoImplicit false
noncomputable section

namespace RudinEC
open WeierstrassCurve

variable {U V : ℤ} {P Q : (E U V).Point}

theorem prim (P : (E U V).Point) : IsCoprime (X P) (Z P) := by
  match P with
  | 0 => simpa using (show IsCoprime (1 : ℤ) 0 from isCoprime_one_left)
  | .some x y h => simpa using x.isCoprime_num_den

theorem Z_pos (h : P ≠ 0) : 0 < Z P := by
  match P with
  | 0 => contradiction
  | .some x y e =>
    rw [Z_some]
    exact_mod_cast x.den_pos

def xNum (U V a b c d : ℤ) := (a*c-U*V*b*d)^2
def xMid (U V a b c d : ℤ) :=
  2*((a*c+U*V*b*d)*(a*d+b*c)+2*(U+V)*a*c*b*d)
def xDen (a b c d : ℤ) := (a*d-b*c)^2
def denom (U V a b : ℤ) := 4*a*b*(a+U*b)*(a+V*b)

theorem differential {a b c d : ℤ} (r : Rep P a b) (s : Rep Q c d) :
    ∃ t : ℚ, t ≠ 0 ∧
      (xNum U V a b c d : ℚ) = t * ((P+Q).xRep 0 * (P-Q).xRep 0) ∧
      (xMid U V a b c d : ℚ) =
        t * ((P+Q).xRep 0 * (P-Q).xRep 1 + (P+Q).xRep 1 * (P-Q).xRep 0) ∧
      (xDen a b c d : ℚ) = t * ((P+Q).xRep 1 * (P-Q).xRep 1) := by
  obtain ⟨v,hv,ea,eb⟩ := r
  obtain ⟨w,hw,ec,ed⟩ := s
  obtain ⟨z,hz,f⟩ := Affine.Point.sym2x_add_sub_eq_addSubMap_sym2x P Q
  refine ⟨(v*w)^2*z, mul_ne_zero (pow_ne_zero _ (mul_ne_zero hv hw)) hz, ?_, ?_, ?_⟩
  · have e := congrFun f 0
    simp [addSubMap, Affine.Point.sym2x_eq, b₂, b₄, b₆, b₈] at e
    rw [mul_assoc ((v*w)^2) z, e]
    unfold xNum
    push_cast
    rw [ea,eb,ec,ed]
    dsimp only [E]
    ring
  · have e := congrFun f 1
    simp [addSubMap, Affine.Point.sym2x_eq, b₂, b₄, b₆, b₈] at e
    rw [mul_assoc ((v*w)^2) z, e]
    unfold xMid
    push_cast
    rw [ea,eb,ec,ed]
    dsimp only [E]
    ring
  · have e := congrFun f 2
    simp [addSubMap, Affine.Point.sym2x_eq] at e
    rw [mul_assoc ((v*w)^2) z, e]
    unfold xDen
    push_cast
    rw [ea,eb,ec,ed]
    ring

theorem duplicate {a b : ℤ} (r : Rep P a b) :
    Rep (P+P) (xNum U V a b a b) (denom U V a b) := by
  obtain ⟨t,ht,m,n,_⟩ := differential r r
  rw [sub_self] at m n
  have k : xMid U V a b a b = denom U V a b := by unfold xMid denom; ring
  rw [k] at n
  exact ⟨t,ht,by simpa using m,by simpa using n⟩

theorem adjacent {a b c d B : ℤ}
    (r : Rep P a b) (s : Rep Q c d) (h : B ≠ 0)
    (f : (P-Q).xRep = ![(B:ℚ),1]) :
    Rep (P+Q) (xNum U V a b c d) (B*xDen a b c d) := by
  obtain ⟨t,ht,m,_,n⟩ := differential r s
  simp only [f,Matrix.cons_val_zero,Matrix.cons_val_one,mul_one] at m n
  refine ⟨t*B,mul_ne_zero ht (by exact_mod_cast h),?_,?_⟩
  · rw [m]; ring
  rw [Int.cast_mul,n]
  ring

end RudinEC
