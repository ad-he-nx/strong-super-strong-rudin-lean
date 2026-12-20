module

public import Pivot.Select

@[expose] public section

/-! Penultimate-pivot specialization of Pivot.Select for even steps. -/
set_option autoImplicit false
namespace RudinPivot.Block

theorem penultimate (n : Fin 5 → ℕ) (q a : ℕ) (hq : 0 < q) (ha : 0 < a) (even : 2 ∣ q)
    (cop : Nat.Coprime q a) (mono : StrictMono n)
    (hits : ∀ i, IsSquare (q * n i + a)) : ∃ A : Data q (n 4 - n 0),
      A.D 0 = (n 3 : ℤ) - n 0 ∧ A.D 1 = (n 3 : ℤ) - n 1 ∧
      A.D 2 = (n 3 : ℤ) - n 2 ∧ A.D 3 = (n 3 : ℤ) - n 4 := by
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
  let p : Fin 5 := 3
  have top : (3 : Fin 5) ≤ p := le_rfl
  have odd : ¬ 2 ∣ x p := fun dv => by
    have k := Nat.dvd_gcd even dv
    rw [(primitive p).gcd_eq_one] at k
    exact Nat.prime_two.ne_one (Nat.eq_one_of_dvd_one k)
  have m3 : (x p).factorization 2 ≤ (x 3).factorization 2 := le_rfl
  have m4 : (x p).factorization 2 ≤ (x 4).factorization 2 := by
    rw [Nat.factorization_eq_zero_of_not_dvd odd]
    exact Nat.zero_le _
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
  }, rfl, rfl, rfl, rfl⟩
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

end RudinPivot.Block
