module

public import RudinABC.Normalize
public import Pivot.CompanionModulus
public import Mathlib.Algebra.Prime.Lemmas
public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.GCD.BigOperators
public import Mathlib.Data.Nat.Prime.Int
public import Mathlib.Data.ZMod.Basic

/-! Local estimates for signed arithmetic progressions.

This interface uses the natural residue counts in Smith's `Pivot`
development, based on Vincent Koc's work. One representative for the
largest modulus also represents the start at every divisor. -/

@[expose] public section

namespace RudinABC

open Finset RudinsConjecture.ResidueBounds

theorem odd_prime_power_sign {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (x r : ℤ) (hr : ¬ (p : ℤ) ∣ r) (h : (p : ℤ)^k ∣ x^2 - r^2) :
    (p : ℤ)^k ∣ x-r ∨ (p : ℤ)^k ∣ x+r := by
  rw [sq_sub_sq] at h
  have P := Nat.prime_iff_prime_int.mp hp
  by_cases a : (p : ℤ) ∣ x + r
  · have ne : ¬ (p : ℤ) ∣ x - r := by
      intro b
      have c : (p : ℤ) ∣ 2 * r := by
        rw [show 2 * r = x + r - (x-r) by ring]
        exact dvd_sub a b
      have h₂ : p ∣ 2 := by exact_mod_cast (P.dvd_or_dvd c).resolve_right hr
      exact hp2 (((Nat.dvd_prime Nat.prime_two).mp h₂).resolve_left hp.ne_one)
    exact Or.inr (P.pow_dvd_of_dvd_mul_right k ne h)
  · exact Or.inl (P.pow_dvd_of_dvd_mul_left k a h)

private theorem removeEven {u v : ℤ} {k : ℕ} (hu : ¬ 4 ∣ u)
    (h : (2 : ℤ)^(k+1) ∣ u * v) : (2 : ℤ)^k ∣ v := by
  by_cases he : 2 ∣ u
  · obtain ⟨z, rfl⟩ := he
    have hz : ¬ 2 ∣ z := by omega
    rw [pow_succ', mul_assoc] at h
    exact Int.prime_two.pow_dvd_of_dvd_mul_left k hz
      ((mul_dvd_mul_iff_left (by decide : (2 : ℤ) ≠ 0)).mp h)
  · exact Int.prime_two.pow_dvd_of_dvd_mul_left k he
      ((pow_dvd_pow 2 (Nat.le_succ k)).trans h)

theorem two_power_sign {k : ℕ} (x r : ℤ) (hr : ¬ (2 : ℤ) ∣ r)
    (h : (2 : ℤ)^(k+1) ∣ x^2 - r^2) :
    (2 : ℤ)^k ∣ x-r ∨ (2 : ℤ)^k ∣ x+r := by
  rw [sq_sub_sq] at h
  by_cases h₄ : 4 ∣ x+r
  · rw [mul_comm] at h
    exact Or.inr (removeEven (by omega) h)
  · exact Or.inl (removeEven h₄ h)

noncomputable def residueSet (m : ℕ) [NeZero m] (a : ℤ) : Finset (ZMod m) :=
  Finset.univ.filter (fun t => t^2 = (a : ZMod m))

theorem mem_residueSet (m : ℕ) [NeZero m] (a : ℤ) (x : ZMod m) :
    x ∈ residueSet m a ↔ x^2 = (a : ZMod m) :=
  Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))

noncomputable def residueCount (m : ℕ) (a : ℤ) : ℕ :=
  if hm : m ≠ 0 then @Finset.card _ (@residueSet m ⟨hm⟩ a) else 0

theorem residueCount_eq (m : ℕ) [NeZero m] (a : ℤ) :
    residueCount m a = (residueSet m a).card := by simp [residueCount, NeZero.ne m]

private theorem convertRoots {m : ℕ} [NeZero m] {a : ℤ} {u : ℕ}
    (hu : (u : ZMod m) = (a : ZMod m)) :
    residueCount m a = (roots m u).card := by
  rw [residueCount_eq]
  refine Finset.card_bij' (fun t _ => t.val) (fun n _ => (n : ZMod m)) ?_ ?_ ?_ ?_
  · intro t ht
    refine mem_filter.mpr ⟨mem_range.mpr t.val_lt, ?_⟩
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, ZMod.natCast_zmod_val, hu]
    exact (mem_residueSet m a t).mp ht
  · intro n hn
    rw [mem_residueSet, ← hu, ← Nat.cast_pow, ZMod.natCast_eq_natCast_iff]
    exact (mem_filter.mp hn).2
  · exact fun t _ => ZMod.natCast_zmod_val t
  · exact fun n hn => ZMod.val_natCast_of_lt (mem_range.mp (mem_filter.mp hn).1)

private theorem atDivisor {d m : ℕ} [NeZero m] (hd : d ∣ m) (a : ℤ) :
    ((a : ZMod m).val : ZMod d) = (a : ZMod d) := by
  rw [ZMod.natCast_val, ZMod.cast_intCast hd]

private theorem unitRoot {p : ℕ} (hp : p.Prime) (k : ℕ)
    (a : ℤ) (h : ¬ (p : ℤ) ∣ a) [NeZero (p^k)] :
    (a : ZMod (p^k)).val.Coprime (p^k) := by
  by_cases e : k = 0
  · simp [e]
  apply Nat.Coprime.pow_right
  apply Nat.Coprime.symm
  apply hp.coprime_iff_not_dvd.mpr
  intro dv
  apply h
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← atDivisor (dvd_pow_self p e) a]
  exact (ZMod.natCast_eq_zero_iff _ _).mpr dv

theorem residueCount_odd_prime_pow {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (_hk : k ≠ 0) (a : ℤ) (ha : ¬ (p : ℤ) ∣ a) :
    residueCount (p^k) a ≤ 2 := by
  have : NeZero (p^k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  rw [convertRoots (ZMod.natCast_zmod_val (a : ZMod (p^k)))]
  exact odd_prime_power hp hp2 k (unitRoot hp k a ha)

theorem residueCount_two_pow {k : ℕ} (_hk : k ≠ 0) (a : ℤ) (ha : ¬ (2 : ℤ) ∣ a) :
    residueCount (2^k) a ≤ 4 := by
  rw [convertRoots (ZMod.natCast_zmod_val (a : ZMod (2^k)))]
  exact prime_power_four Nat.prime_two k (unitRoot Nat.prime_two k a (by simpa using ha))

theorem residueCount_mul_le {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hcop : m.Coprime n) (a : ℤ) :
    residueCount (m*n) a ≤ residueCount m a * residueCount n a := by
  have : NeZero m := ⟨hm.ne'⟩
  have : NeZero n := ⟨hn.ne'⟩
  rw [convertRoots (ZMod.natCast_zmod_val (a : ZMod (m*n))),
    convertRoots (atDivisor (dvd_mul_right m n) a),
    convertRoots (atDivisor (dvd_mul_left n m) a)]
  exact roots_mul_le hm hn hcop _

private def localCap (p : ℕ) := (if p = 2 then 2 else 1) * 2

private theorem factorBound (q : ℕ) (hq : 0 < q) (a : ℤ)
    (hc : IsCoprime a (q : ℤ)) :
    residueCount q a ≤ ∏ p ∈ q.primeFactors, localCap p := by
  induction q using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one =>
    rw [residueCount_eq, Nat.primeFactors_one, prod_empty]
    exact (card_le_univ _).trans_eq (ZMod.card 1)
  | prime_pow p k hp hk =>
    have prime := Nat.prime_iff_prime_int.mp hp
    have nd : ¬ (p : ℤ) ∣ a := by
      intro h
      rw [Nat.cast_pow] at hc
      exact prime.not_isUnit (hc.isUnit_of_dvd' h (dvd_pow_self _ hk.ne'))
    rw [Nat.primeFactors_prime_pow hk.ne' hp, prod_singleton, localCap]
    split
    · subst p
      exact residueCount_two_pow hk.ne' a (by simpa using nd)
    · rename_i e
      exact residueCount_odd_prime_pow hp e hk.ne' a nd
  | coprime u v hu hv cp ih jh =>
    have hu' : 0 < u := by omega
    have hv' : 0 < v := by omega
    rw [Nat.primeFactors_mul hu'.ne' hv'.ne', prod_union cp.disjoint_primeFactors]
    rw [Nat.cast_mul] at hc
    exact (residueCount_mul_le hu' hv' cp a).trans (Nat.mul_le_mul
      (ih hu' (hc.of_isCoprime_of_dvd_right (dvd_mul_right _ _)))
      (jh hv' (hc.of_isCoprime_of_dvd_right (dvd_mul_left _ _))))

theorem residueCount_le_two_pow (q : ℕ) (hq : 0 < q) (a : ℤ)
    (hc : IsCoprime a (q : ℤ)) :
    residueCount q a ≤ 2 * 2^q.primeFactors.card := by
  refine (factorBound q hq a hc).trans ?_
  unfold localCap
  rw [prod_mul_distrib, prod_const]
  apply Nat.mul_le_mul_right
  rw [Finset.prod_ite_eq' _ 2 (fun _ => 2)]
  split <;> decide

def omegaFactor (q : ℕ) : ℕ := 2^q.primeFactors.card

/-- Absorb at most B small factors into the constant. Every other
factor B is bounded by the prime it represents. -/
theorem omegaFactor_pow_le (q L : ℕ) (hq : 0 < q) :
    omegaFactor q ^ L ≤ (2^L)^(2^L) * q := by
  let B : ℕ := 2^L
  let S := q.primeFactors
  have bound : (S.filter (· < B)).card ≤ B := by
    rw [← card_range B] -- cardinality of the ambient interval
    simpa using (card_le_card (show S.filter (· < B) ⊆ range B from
      fun _ h => mem_range.mpr (mem_filter.mp h).2))
  calc
    omegaFactor q ^ L = ∏ _p ∈ S, B := by
      rw [prod_const, omegaFactor, ← pow_mul, Nat.mul_comm, pow_mul]
    _ ≤ ∏ p ∈ S, (if p < B then B else 1) * p := by
      apply Finset.prod_le_prod
      intro p hp
      have pos := Nat.pos_of_mem_primeFactors hp
      split
      · exact Nat.le_mul_of_pos_right _ pos
      · omega
    _ = B^(S.filter (· < B)).card * ∏ p ∈ S, p := by
      rw [prod_mul_distrib, ← prod_filter (fun p => p < B) (fun _ => B), prod_const]
    _ ≤ B^B * q := Nat.mul_le_mul
      (Nat.pow_le_pow_right (by unfold B; positivity) bound)
      (Nat.le_of_dvd hq (Nat.prod_primeFactors_dvd q))

end RudinABC
