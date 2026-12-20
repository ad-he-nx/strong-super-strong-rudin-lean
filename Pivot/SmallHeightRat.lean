module

public import Pivot.SmallCurve
public import Pivot.SmallGroup
public import Mathlib.NumberTheory.Height.EllipticCurve
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
The rational abscissa height in base two. Use Michael Stoll's
parallelogram and finiteness theorems in Mathlib and the rational
normalization in NumberTheory.Height.NumberField. The numerical
bounds on the reduced maxima are explicit inputs.
-/
set_option autoImplicit false
noncomputable section

namespace RudinEC
variable {U V : ℤ}

def ht (P : (E U V).Point) : ℝ := P.naiveHeight / Real.log 2

def heightMax (P : (E U V).Point) : ℕ := max (X P).natAbs (Z P).natAbs

lemma ht_log_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

/-- At infinity the rational argument is 1, while the chosen
homogeneous coordinates are (1,0). Both maxima are 1. -/
lemma heightMax_eq (P : (E U V).Point) :
    max (P.xRep 0).num.natAbs (P.xRep 0).den = heightMax P := by
  match P with
  | 0 => simp [heightMax]
  | .some x y h => simp [heightMax]

lemma heightMax_pos (P : (E U V).Point) : 0 < heightMax P := by
  rw [← heightMax_eq P]
  exact lt_of_lt_of_le (P.xRep 0).den_pos (le_max_right ..)

lemma ht_max (P : (E U V).Point) :
    ht P = Real.log (heightMax P : ℝ) / Real.log 2 := by
  rw [ht,WeierstrassCurve.Affine.Point.naiveHeight_eq_logHeight₁,Rat.logHeight₁_eq_log_max,heightMax_eq P]

theorem ht_eq (P : (E U V).Point) :
    ht P = Real.log ((max (X P).natAbs (Z P).natAbs : ℕ) : ℝ) / Real.log 2 :=
  ht_max P

@[simp] theorem ht_zero : ht (0 : (E U V).Point) = 0 := by
  rw [ht_eq]
  simp

@[simp] theorem ht_neg (P : (E U V).Point) : ht (-P) = ht P := by
  simp only [ht,WeierstrassCurve.Affine.Point.naiveHeight_eq_logHeight,WeierstrassCurve.Affine.Point.xRep_neg]

lemma ht_nonneg (P : (E U V).Point) : 0 ≤ ht P := by
  rw [ht,WeierstrassCurve.Affine.Point.naiveHeight_eq_logHeight]
  exact div_nonneg (Height.logHeight_nonneg P.xRep) ht_log_two_pos.le

lemma ht_finite (U V : ℤ) (B : ℝ) : {P : (E U V).Point | ht P ≤ B}.Finite := by
  refine (WeierstrassCurve.Affine.finite_naiveHeight_le (E U V) (B * Real.log 2)).subset ?_
  intro P hP
  change P.naiveHeight / Real.log 2 ≤ B at hP
  exact (div_le_iff₀ ht_log_two_pos).mp hP

theorem ht_data (U V : ℤ) [(E U V).IsElliptic] :
    RudinDescent.HeightData (ht (U := U) (V := V)) := by
  refine ⟨ht_nonneg,ht_finite U V,?_⟩
  obtain ⟨C,hC⟩ := WeierstrassCurve.Affine.approx_parallelogram_law (E U V)
  refine ⟨C / Real.log 2,fun P Q => ?_⟩
  have e : ht (P+Q) + ht (P-Q) - 2*(ht P+ht Q) =
      ((P+Q).naiveHeight + (P-Q).naiveHeight -
        2*(P.naiveHeight+Q.naiveHeight)) / Real.log 2 := by
    unfold ht
    ring
  rw [e,abs_div,abs_of_pos ht_log_two_pos]
  exact div_le_div_of_nonneg_right (hC P Q) ht_log_two_pos.le

/-- Convert power-of-two thresholds without rounding a real logarithm. -/
theorem ht_le_iff (P : (E U V).Point) (L : ℕ) :
    ht P ≤ (L:ℝ) ↔ heightMax P ≤ 2^L := by
  have pos : 0 < (heightMax P:ℝ) := by exact_mod_cast heightMax_pos P
  rw [ht_max,div_le_iff₀ ht_log_two_pos,← Real.log_pow,
    Real.log_le_log_iff pos (by positivity)]
  norm_cast

theorem le_ht_iff (P : (E U V).Point) (L : ℕ) :
    (L:ℝ) ≤ ht P ↔ 2^L ≤ heightMax P := by
  have pos : 0 < (heightMax P:ℝ) := by exact_mod_cast heightMax_pos P
  rw [ht_max,le_div_iff₀ ht_log_two_pos,← Real.log_pow,
    Real.log_le_log_iff (by positivity) pos]
  norm_cast

lemma log_le_add_of_le_pow_mul {M N C : ℕ} (hm : 0 < M) (hn : 0 < N)
    (le : M ≤ 2^C * N) :
    Real.log (M:ℝ) ≤ (C:ℝ)*Real.log 2 + Real.log (N:ℝ) := by
  have bound : (M:ℝ) ≤ 2^C * (N:ℝ) := by exact_mod_cast le
  have pos : 0 < (M:ℝ) := by exact_mod_cast hm
  have h := Real.log_le_log pos bound
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow] at h
  exact h

/-- The two inequalities on positive integer maxima control the
difference of the corresponding normalized logarithms. -/
theorem log_ratio_error {M M' d C : ℕ} (hm : 0 < M) (hm' : 0 < M')
    (lo : M^d ≤ 2^C * M') (hi : M' ≤ 2^C * M^d) :
    |Real.log (M':ℝ) / Real.log 2 - (d:ℝ)*(Real.log (M:ℝ) / Real.log 2)| ≤ (C:ℝ) := by
  have a := log_le_add_of_le_pow_mul (pow_pos hm d) hm' lo
  have b := log_le_add_of_le_pow_mul hm' (pow_pos hm d) hi
  rw [Nat.cast_pow,Real.log_pow] at a b
  rw [← mul_div_assoc,← sub_div,abs_div,abs_of_pos ht_log_two_pos,
    div_le_iff₀ ht_log_two_pos,abs_le]
  constructor <;> linarith only [a,b]

theorem log_ratio_error_200 {M M' : ℕ} (hm : 0 < M) (hm' : 0 < M')
    (lo : M^4 ≤ 2^200 * M') (hi : M' ≤ 2^200 * M^4) :
    |Real.log (M':ℝ) / Real.log 2 - 4*(Real.log (M:ℝ) / Real.log 2)| ≤ 200 := by
  have h := log_ratio_error (d:=4) (C:=200) hm hm' lo hi
  norm_num only [Nat.cast_ofNat] at h
  exact h

/-- Apply at P and Q, for instance when the caller has obtained the
two bounds for Q = P + P in normalized integer coordinates. -/
theorem ht_error_of_bounds {P Q : (E U V).Point}
    (lo : heightMax P ^ 4 ≤ 2^200 * heightMax Q)
    (hi : heightMax Q ≤ 2^200 * heightMax P ^ 4) :
    |ht Q - 4*ht P| ≤ 200 := by
  rw [ht_max Q,ht_max P]
  exact log_ratio_error_200 (heightMax_pos P) (heightMax_pos Q) lo hi

end RudinEC
