module

public import Pivot.DetEnergy
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section

/-! D4. Squared Hadamard inequality by simultaneous row elimination. -/
set_option autoImplicit false
noncomputable section
namespace RudinDet
open Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem orthogonal_det (M : Matrix ι ι ℝ)
    (orth : ∀ i j, i ≠ j → pairs (M i) (M j) = 0) :
    M.det^2 = ∏ i, mass (M i) := by
  have mat : M * Mᵀ = Matrix.diagonal (fun i => mass (M i)) := by
    ext i j
    rw [Matrix.diagonal_apply,Matrix.mul_apply]
    simp only [Matrix.transpose_apply]
    by_cases e : i = j
    · subst j
      rw [ite_eq_left rfl]
      exact pairs_self (M i)
    rw [ite_eq_right e]
    exact orth i j e
  rw [sq,← Matrix.det_diagonal, ← mat, Matrix.det_mul, Matrix.det_transpose]

private theorem orthogonalize (I : Finset ι) (M : Matrix ι ι ℝ)
    (orth : ∀ i, i ∉ I → ∀ j, i ≠ j → pairs (M i) (M j) = 0) :
    M.det^2 ≤ ∏ i, mass (M i) := by
  induction I using Finset.induction_on generalizing M with
  | empty => exact (orthogonal_det M (fun i => orth i (Finset.notMem_empty i))).le
  | @insert k I hk ih =>
    by_cases nz : mass (M k) = 0
    · have zero (j : ι) : M k j = 0 := by
        by_contra ne
        exact (mass_pos (v := M k) (i := j) ne).ne' nz
      rw [Matrix.det_eq_zero_of_row_eq_zero k zero, zero_pow (by decide : 2 ≠ 0)]
      exact Finset.prod_nonneg fun _ _ => mass_nonneg _
    let c (i : ι) := if i = k then 0 else -(pairs (M k) (M i)) / mass (M k)
    let N : Matrix ι ι ℝ := Matrix.of fun i j => M i j + c i * M k j
    have expr (i : ι) : N i = fun j => M i j + c i * M k j := rfl
    have ck : c k = 0 := ite_eq_left rfl
    have same (i : ι) (h : c i = 0) : N i = M i := by
      rw [expr,h]; simp
    have eq : N.det = M.det :=
      Matrix.det_eq_of_forall_row_eq_smul_add_const c k ck (fun _ _ => rfl)
    have dec (i : ι) : mass (N i) ≤ mass (M i) := by
      by_cases e : i = k
      · exact (congrArg mass (same i (e.symm ▸ ck))).le
      rw [expr, mass_update, pairs_comm (M i) (M k)]
      have h : c i = -(pairs (M k) (M i)) / mass (M k) := ite_eq_right e
      have z : 2*c i*pairs (M k) (M i)+(c i)^2*mass (M k) =
          -(c i)^2*mass (M k) := by
        rw [h]
        field_simp
        ring
      rw [add_assoc,z]
      exact add_le_of_nonpos_right
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (mass_nonneg _))
    have ort : ∀ i, i ∉ I → ∀ j, i ≠ j → pairs (N i) (N j) = 0 := by
      intro i hi j ne
      by_cases e : i = k
      · subst i
        rw [same k ck,expr j,pairs_right,pairs_self]
        rw [show c j = -(pairs (M k) (M j)) / mass (M k) from ite_eq_right ne.symm,
          div_mul_cancel₀ _ nz]
        ring
      have oi := orth i (by simp [e,hi])
      have ci : c i = 0 := by simp [c,e,pairs_comm (M k) (M i),oi k e]
      rw [same i ci,expr j,pairs_right,oi j ne,oi k e]
      ring
    rw [← eq]
    exact (ih N ort).trans (Finset.prod_le_prod₀ (fun _ _ => mass_nonneg _) fun i _ => dec i)

theorem hadamard (M : Matrix ι ι ℝ) : M.det^2 ≤ ∏ i, mass (M i) :=
  orthogonalize Finset.univ M (by simp)

end RudinDet
