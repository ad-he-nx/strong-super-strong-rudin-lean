module

public import Pivot.SmallIntegral
public import Mathlib.Algebra.Module.NatInt
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! Translation by each rational point of order two. -/

set_option autoImplicit false
noncomputable section
namespace RudinEC
open WeierstrassCurve
variable {U V r : ℤ} {P F : (E U V).Point}

def derivative (U V r : ℤ) := 3*r^2 + 2*(U+V)*r + U*V

def offset (r : ℤ) (P : (E U V).Point) := X P - r * Z P

theorem coprime_offset (P : (E U V).Point) (r : ℤ) : IsCoprime (offset r P) (Z P) := by
  apply IsCoprime.of_add_mul_right_left (z:=r)
  simpa [offset] using prim P

theorem translate_middle (a b : ℤ) (root : r*(r+U)*(r+V) = 0) :
    xMid U V a b r 1 = 2*(a-r*b)*(r*(a-r*b)+derivative U V r*b) := by
  unfold xMid derivative
  linear_combination 4*b^2*root

theorem translate (P : (E U V).Point) (root : r*(r+U)*(r+V) = 0)
    (ht : -F = F) (hx : F.xRep = ![(r:ℚ),1]) :
    (offset r P = 0 ↔ Z (P+F) = 0) ∧
    offset r P * offset r (P+F) = derivative U V r * Z P * Z (P+F) := by
  have hF : Rep F r 1 := ⟨1, one_ne_zero, by simp [hx], by simp [hx]⟩
  obtain ⟨t,ht',_,m,n⟩ := differential (rep P) hF
  rw [sub_eq_add_neg, ht, translate_middle _ _ root] at m
  rw [sub_eq_add_neg, ht] at n
  obtain ⟨z,hz,ax,az⟩ := rep (P+F)
  have d : xDen (X P) (Z P) r 1 = offset r P ^ 2 := by
    simp [xDen, offset, mul_comm]
  rw [d] at n
  have k : offset r P = 0 ↔ Z (P+F) = 0 := by
    have k' : ((offset r P:ℚ))^2 = 0 ↔ (Z (P+F):ℚ) = 0 := by
      rw [az, ← Int.cast_pow,n]
      simp [ht',hz]
    simpa using k'
  refine ⟨k,?_⟩
  rcases eq_or_ne (offset r P) 0 with e|e
  · simp [e,k.mp e]
  have w : 2 * offset r P * (r * offset r P + derivative U V r * Z P) * Z (P+F) =
      2 * offset r P ^ 2 * X (P+F) := by
    apply Int.cast_injective (α:=ℚ)
    unfold offset at n ⊢
    rw [Int.cast_mul, Int.cast_mul _ (X (P+F)), Int.cast_mul 2 ((X P-r*Z P) ^ 2),
      m,n,ax,az]
    push_cast
    ring
  apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (2:ℤ) ≠ 0) e)
  unfold offset at w ⊢
  linear_combination -w

theorem translate_integral (P : (E U V).Point) (root : r*(r+U)*(r+V) = 0)
    (ht : -F = F) (hx : F.xRep = ![(r:ℚ),1]) :
    Z (P+F) = 1 ↔ offset r P ≠ 0 ∧ offset r P ∣ derivative U V r := by
  obtain ⟨e,m⟩ := translate P root ht hx
  constructor
  · intro h
    rw [h,mul_one] at m
    refine ⟨fun f => one_ne_zero (h.symm.trans (e.mp f)),?_⟩
    exact (coprime_offset P r).dvd_of_dvd_mul_right ⟨_,m.symm⟩
  rintro ⟨h,⟨d,f⟩⟩
  rw [f] at m
  have a : offset r (P+F) = d * (Z P * Z (P+F)) := mul_left_cancel₀ h (by
    rw [m]
    ring)
  have u : IsUnit (Z (P+F)) :=
    (coprime_offset (P+F) r).symm.isUnit_of_dvd (by rw [a]; exact dvd_mul_of_dvd_right (dvd_mul_left ..) _)
  have := Z_nonneg (P+F)
  rcases Int.isUnit_iff.mp u with v|v <;> omega

lemma actAdd {A : Type*} [AddCommGroup A] (m : ℤ) (P Q : A) :
    m • (P+Q) = m • P + m • Q := smul_add m P Q

lemma actZero {A : Type*} [AddCommGroup A] (P : A) :
    (0 : ℤ) • P = 0 := zero_smul _ _

lemma actFixed {A : Type*} [AddCommGroup A] {T : A} {m : ℤ} (hm : Odd m) (ht : -T = T) :
    m • T = T := by
  obtain ⟨n, hn⟩ := hm
  have he : (2:ℤ) • T = 0 := by rw [two_zsmul, ← neg_eq_iff_add_eq_zero]; exact ht
  rw [hn,add_smul,one_smul,mul_comm (2:ℤ),mul_smul,he,smul_zero,zero_add]

theorem translate_divisor (P : (E U V).Point) (root : r*(r+U)*(r+V) = 0)
    (ht : -F = F) (hx : F.xRep = ![(r:ℚ),1])
    (m : ℤ) (hm : Odd m) (htarget : Z (m • P + F) = 1) :
    offset r P ≠ 0 ∧ offset r P ∣ derivative U V r := by
  have mf : m • F = F := actFixed hm ht
  apply (translate_integral P root ht hx).mp
  exact integral_of_multiple (m:=m) (by rw [actAdd,mf]; exact htarget)

end RudinEC
