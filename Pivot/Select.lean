module

public import Pivot.Data
public import Mathlib.Order.Fin.Basic
public import Mathlib.Data.Int.NatAbs
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Algebra.Group.Even
public import Mathlib.Algebra.Divisibility.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
The elementary selection step of the five-hit argument.
The pivot is the root with smaller two-adic order at the last two
positions. The subtracted positions remain in their original order.
-/

set_option autoImplicit false

namespace RudinPivot
namespace Selection

theorem diameter {n : Fin 5 → ℕ} (mono : StrictMono n) (i j : Fin 5) :
    ((n i : ℤ) - (n j : ℤ)).natAbs ≤ n 4 - n 0 := by
  have top : ∀ k : Fin 5, k ≤ 4 := by decide
  have il := mono.monotone (Fin.zero_le i)
  have jl := mono.monotone (Fin.zero_le j)
  have iu := mono.monotone (top i)
  have ju := mono.monotone (top j)
  rcases le_total (n i) (n j) with h|h
  · rw [Int.natAbs_natCast_sub_natCast_of_le h]
    omega
  · rw [Int.natAbs_natCast_sub_natCast_of_ge h]
    omega

/-- The smaller power of two divides both roots. Its square is
coprime to the step and divides the difference of the two indices. -/
theorem gap {n x : Fin 5 → ℕ} {q a : ℕ} (mono : StrictMono n)
    (value : ∀ i, q * n i + a = x i ^ 2)
    (p : Fin 5) (cop : Nat.Coprime q (x p))
    (m3 : (x p).factorization 2 ≤ (x 3).factorization 2)
    (m4 : (x p).factorization 2 ≤ (x 4).factorization 2) :
    ((2 : ℕ) ^ (x p).factorization 2)^2 ≤ n 4 - n 0 := by
  let d : ℕ := 2 ^ (x p).factorization 2
  have dp : d ∣ x p := Nat.ordProj_dvd (x p) 2
  have d3 : d ∣ x 3 := (Nat.pow_dvd_pow 2 m3).trans (Nat.ordProj_dvd (x 3) 2)
  have d4 : d ∣ x 4 := (Nat.pow_dvd_pow 2 m4).trans (Nat.ordProj_dvd (x 4) 2)
  have h34 := mono (show (3 : Fin 5) < 4 by decide)
  have eqn : q * (n 4 - n 3) + x 3 ^ 2 = x 4 ^ 2 := by
    rw [← value 3, ← value 4, ← add_assoc, ← mul_add, Nat.sub_add_cancel h34.le]
  have prod : d^2 ∣ q * (n 4 - n 3) := by
    apply (Nat.dvd_add_iff_left (pow_dvd_pow_of_dvd d3 2)).mpr
    rw [eqn]
    exact pow_dvd_pow_of_dvd d4 2
  have c : d.Coprime q := Nat.Coprime.of_dvd_left dp cop.symm
  have div : d^2 ∣ n 4 - n 3 := (c.pow_left 2).dvd_of_dvd_mul_left prod
  have le := Nat.le_of_dvd (Nat.sub_pos_of_lt h34) div
  have h03 := mono (show (0 : Fin 5) < 3 by decide)
  exact le.trans (by omega)

theorem parity {b L : ℕ} (le : ((2 : ℕ) ^ b.factorization 2)^2 ≤ L) :
    2 * (b.factorization 2 : ℝ) * Real.log 2 ≤ Real.log (L : ℝ) := by
  have cast : ((2 : ℝ) ^ b.factorization 2)^2 ≤ (L : ℝ) := by exact_mod_cast le
  have bound := Real.log_le_log
    (show 0 < ((2 : ℝ) ^ b.factorization 2)^2 by positivity) cast
  rw [Real.log_pow, Real.log_pow] at bound
  norm_num only [Nat.cast_ofNat] at bound
  simpa only [mul_assoc] using bound

end Selection

/-- Select rank 3 or rank 4 by two-adic order and retain the other
four roots in increasing order. All indexing is zero based. -/
theorem select (n : Fin 5 → ℕ) (q a : ℕ) (hq : 0 < q) (ha : 0 < a)
    (cop : Nat.Coprime q a) (mono : StrictMono n)
    (hits : ∀ i, IsSquare (q * n i + a)) : Nonempty (Data q (n 4 - n 0)) := by
  have squares (i : Fin 5) : ∃ r : ℕ, q * n i + a = r^2 :=
    IsSquare.exists_sq _ (hits i)
  let x (i : Fin 5) := Classical.choose (squares i)
  have value (i : Fin 5) : q * n i + a = x i ^ 2 := Classical.choose_spec (squares i)
  have positive (i : Fin 5) : 0 < x i := by
    have h : 0 < x i ^ 2 := by rw [← value i]; positivity
    apply Nat.pos_of_ne_zero
    intro z
    rw [z] at h
    norm_num at h
  have primitive (i : Fin 5) : q.Coprime (x i) := by
    have h := (Nat.coprime_mul_left_add_right q a (n i)).mpr cop
    rw [value i] at h
    exact (Nat.coprime_pow_right_iff (by decide : 0 < 2) q (x i)).mp h
  have sorted : StrictMono x := by
    intro i j lt
    have h : x i ^ 2 < x j ^ 2 := by
      rw [← value i, ← value j]
      exact Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left (mono lt) hq) a
    exact lt_of_not_ge fun ge => h.not_ge (Nat.pow_le_pow_left ge 2)
  have intValue (i : Fin 5) : (q : ℤ) * (n i : ℤ) + (a : ℤ) = (x i : ℤ)^2 := by
    exact_mod_cast value i
  have existsPivot : ∃ p : Fin 5, (3 : Fin 5) ≤ p ∧
      (x p).factorization 2 ≤ (x 3).factorization 2 ∧
      (x p).factorization 2 ≤ (x 4).factorization 2 := by
    rcases le_total ((x 3).factorization 2) ((x 4).factorization 2) with h|h
    · exact ⟨3,le_rfl,le_rfl,h⟩
    · exact ⟨4,by decide,h,le_rfl⟩
  obtain ⟨p,top,m3,m4⟩ := existsPivot
  let rest : Fin 4 → Fin 5 := p.succAbove
  have hr : StrictMono rest := Fin.strictMono_succAbove p
  let D (i : Fin 4) : ℤ := (n p : ℤ) - (n (rest i) : ℤ)
  have h01 := mono (show (0 : Fin 5) < 1 by decide)
  have h12 := mono (show (1 : Fin 5) < 2 by decide)
  have h23 := mono (show (2 : Fin 5) < 3 by decide)
  have h34 := mono (show (3 : Fin 5) < 4 by decide)
  have hp := mono.monotone top
  have size : q < x p ^ 2 := by
    have h := Nat.mul_le_mul_left q (show 1 ≤ n p by omega)
    rw [Nat.mul_one] at h
    rw [← value p]
    omega
  have power := Selection.gap mono value p (primitive p) m3 m4
  refine ⟨{
    b := x p
    x := fun i => x (rest i)
    D := D
    wide := by omega
    step := hq
    pos := positive p
    sizes := size
    cop := primitive p
    parity := Selection.parity (b := x p) power
    roots := fun i => positive (rest i)
    eqn := ?_
    nz := ?_
    small := fun i => Selection.diameter mono p (rest i)
    distinct := ?_
    sep := ?_
    large := ?_
  }⟩
  · intro i
    rw [← intValue (rest i), ← intValue p]
    unfold D
    ring
  · intro i h
    have eqn : (n p : ℤ) = (n (rest i) : ℤ) := sub_eq_zero.mp h
    have same : n p = n (rest i) := by exact_mod_cast eqn
    exact Fin.ne_succAbove p i (mono.injective same)
  · intro i j h
    have eqn : n (rest i) = n (rest j) := by
      unfold D at h
      omega
    exact hr.injective (mono.injective eqn)
  · intro i j
    have e : D i - D j = (n (rest j) : ℤ) - (n (rest i) : ℤ) := by
      unfold D
      ring
    rw [e]
    exact Selection.diameter mono (rest j) (rest i)
  · intro i j ne
    have diff : rest i ≠ rest j := fun e => ne (hr.injective e)
    have sides : rest i ≤ p ∨ rest j ≤ p := by omega
    exact sides.imp (fun h => sorted.monotone h) (fun h => sorted.monotone h)

end RudinPivot
