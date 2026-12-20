module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
Centered sign sums and projection. The weighted signs and centering are
from Alexey Kravatskiy, strong-rudin.tex at b9c7abe0, lines 108–186.
This is the elementary variant from the project's prime-short argument.
No square-root, prime-count or asymptotic theorem is needed here.
-/

set_option autoImplicit false
noncomputable section
namespace RudinShort

def val (b : Bool) : ℝ := if b then 1 else -1

theorem val_mul (b : Bool) : val b * val b = 1 := by
  cases b <;> norm_num [val]

theorem exchange {K : ℕ} (I : Finset (Fin K)) (S : Finset ℕ)
    (b : Fin K → Fin K → ℕ → ℝ) :
    (∑ i ∈ I, ∑ j ∈ I, ∑ p ∈ S, b i j p) =
    ∑ p ∈ S, ∑ i ∈ I, ∑ j ∈ I, b i j p := by
  calc
    _ = ∑ i ∈ I, ∑ p ∈ S, ∑ j ∈ I, b i j p := by
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

theorem rank_sum {K : ℕ} (I : Finset (Fin K)) (S : Finset ℕ)
    (w : ℕ → ℝ) (v : ℕ → Fin K → ℝ) :
    (∑ i ∈ I, ∑ j ∈ I, ∑ p ∈ S, w p * v p i * v p j) =
    ∑ p ∈ S, w p * (∑ i ∈ I, v p i)^2 := by
  rw [exchange]
  apply Finset.sum_congr rfl
  intro p _
  rw [sq, Finset.sum_mul]
  simp_rw [Finset.mul_sum, mul_assoc]

/-- A diagonal contribution and an upper bound everywhere off it.
The extra copy of u on each diagonal entry is harmless. -/
theorem matrix_upper {K : ℕ} (I : Finset (Fin K)) (f : Fin K → Fin K → ℝ)
    {z u : ℝ} (hu : 0 ≤ u) (diag : ∀ i, f i i = z)
    (off : ∀ i j, i ≠ j → f i j ≤ u) :
    (∑ i ∈ I, ∑ j ∈ I, f i j) ≤ (I.card : ℝ)*z + (I.card : ℝ)^2*u := by
  have row (i : Fin K) (hi : i ∈ I) : (∑ j ∈ I, f i j) ≤ z + (I.card : ℝ)*u := by
    calc
      _ ≤ ∑ j ∈ I, ((if i = j then z else 0) + u) := by
        apply Finset.sum_le_sum
        intro j _
        by_cases h : i = j
        · subst j
          rw [ite_eq_left rfl, diag]
          exact le_add_of_nonneg_right hu
        · rw [ite_eq_right h, zero_add]
          exact off i j h
      _ = _ := by rw [Finset.sum_add_distrib]; simp [hi]
  calc
    _ ≤ ∑ _i ∈ I, (z + (I.card : ℝ)*u) := Finset.sum_le_sum row
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring

structure Chart (K : ℕ) where
  S : Finset ℕ
  w : ℕ → ℝ
  bit : ℕ → Fin K → Bool
  pos : ∀ p ∈ S, 0 ≤ w p

namespace Chart
variable {K : ℕ} (d : Chart K)

def sign (p : ℕ) (i : Fin K) : ℝ := val (d.bit p i)

theorem sign_mul (p : ℕ) (i : Fin K) : d.sign p i * d.sign p i = 1 :=
  val_mul _

def total : ℝ := ∑ p ∈ d.S, d.w p
def squares : ℝ := ∑ p ∈ d.S, (d.w p)^2
def gram (i j : Fin K) : ℝ := ∑ p ∈ d.S, d.w p * d.sign p i * d.sign p j

theorem total_nonneg : 0 ≤ d.total := Finset.sum_nonneg d.pos

theorem diagonal (i : Fin K) : d.gram i i = d.total := by
  unfold gram total
  simp_rw [mul_assoc, d.sign_mul, mul_one]

theorem symmetric (i j : Fin K) : d.gram i j = d.gram j i := by
  unfold gram
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem first (I : Finset (Fin K)) :
    (∑ i ∈ I, ∑ j ∈ I, d.gram i j) =
      ∑ p ∈ d.S, d.w p * (∑ i ∈ I, d.sign p i)^2 :=
  rank_sum I d.S d.w d.sign

theorem first_nonneg (I : Finset (Fin K)) :
    0 ≤ ∑ i ∈ I, ∑ j ∈ I, d.gram i j := by
  rw [d.first]
  exact Finset.sum_nonneg fun p hp => mul_nonneg (d.pos p hp) (sq_nonneg _)

theorem mixed (p : ℕ) :
    (∑ i : Fin K, ∑ j : Fin K, d.w p * d.sign p i * d.sign p j * d.gram i j) =
    ∑ r ∈ d.S, d.w p * d.w r * (∑ i : Fin K, d.sign p i * d.sign r i)^2 := by
  have term (i j : Fin K) : d.w p * d.sign p i * d.sign p j * d.gram i j =
      ∑ r ∈ d.S, d.w p * d.w r *
        (d.sign p i * d.sign r i) * (d.sign p j * d.sign r j) := by
    rw [gram, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp_rw [term]
  exact rank_sum Finset.univ d.S (fun r => d.w p * d.w r)
    (fun r i => d.sign p i * d.sign r i)

/-- Retain the p = r term of the square expansion separately for each p. -/
theorem second_lower :
    (K : ℝ)^2 * d.squares ≤ ∑ i : Fin K, ∑ j : Fin K, d.gram i j ^ 2 := by
  have split (i j : Fin K) : d.gram i j ^ 2 =
      ∑ p ∈ d.S, d.w p * d.sign p i * d.sign p j * d.gram i j := by
    rw [sq]
    exact Finset.sum_mul _ _ _
  simp_rw [split]
  rw [exchange, squares, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p hp
  rw [d.mixed]
  calc
    _ = d.w p * d.w p * (∑ i : Fin K, d.sign p i * d.sign p i)^2 := by
      simp_rw [d.sign_mul]
      simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, mul_one]
      ring
    _ ≤ _ := Finset.single_le_sum
      (f := fun r => d.w p * d.w r * (∑ i : Fin K, d.sign p i * d.sign r i)^2)
      (fun r hr => mul_nonneg (mul_nonneg (d.pos p hp) (d.pos r hr)) (sq_nonneg _)) hp

theorem center_expand (y : ℝ) :
    (∑ i : Fin K, ∑ j : Fin K, (d.gram i j + y)^2) =
      (∑ i : Fin K, ∑ j : Fin K, d.gram i j ^ 2) +
      2*y*(∑ i : Fin K, ∑ j : Fin K, d.gram i j) + (K : ℝ)^2*y^2 := by
  have exp (x : ℝ) : (x + y)^2 = x^2 + 2*y*x + y^2 := by ring
  simp_rw [exp, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
  ring

theorem center_lower {y : ℝ} (hy : 0 ≤ y) :
    (K : ℝ)^2 * (d.squares + y^2) ≤
      ∑ i : Fin K, ∑ j : Fin K, (d.gram i j + y)^2 := by
  rw [d.center_expand, mul_add]
  have cross := mul_nonneg (show (0:ℝ) ≤ 2*y by positivity) (d.first_nonneg Finset.univ)
  exact add_le_add (d.second_lower.trans (le_add_of_nonneg_right cross)) le_rfl

theorem centered_scalar {k W S y B : ℝ} (hk : 0 < k) (hw : 0 ≤ W)
    (h : W ≤ 4*(k-1))
    (two : k^2*(S+y^2) ≤ k*(W+y)^2 + k^2*B^2) :
    S ≤ 4*W + B^2 := by
  have one : k*(S+y^2) ≤ (W+y)^2 + k*B^2 := by
    apply le_of_mul_le_mul_left _ hk
    nlinarith only [two]
  have a := mul_le_mul_of_nonneg_left h hw
  have b := mul_le_mul_of_nonneg_right h (sq_nonneg y)
  have c := mul_nonneg hw (sq_nonneg (y-4))
  apply le_of_mul_le_mul_left _ hk
  nlinarith only [one,a,b,c]

theorem centered {y B : ℝ} (hK : 0 < K) (hy : 0 ≤ y)
    (h : d.total ≤ 4*((K:ℝ)-1))
    (off : ∀ i j, i ≠ j → -B ≤ d.gram i j + y ∧ d.gram i j + y ≤ B) :
    d.squares ≤ 4*d.total + B^2 := by
  have u := matrix_upper Finset.univ (fun i j => (d.gram i j + y)^2)
    (z := (d.total+y)^2) (sq_nonneg B)
    (fun i => by rw [d.diagonal]) (fun i j hne => sq_le_sq' (off i j hne).1 (off i j hne).2)
  rw [Finset.card_univ, Fintype.card_fin] at u
  exact centered_scalar (by positivity) d.total_nonneg h ((d.center_lower hy).trans u)

theorem fixed_lower (U : Finset ℕ) (I : Finset (Fin K)) (sub : U ⊆ d.S)
    (fixed : ∀ p ∈ U, ∃ a : Bool, ∀ i ∈ I, d.bit p i = a) :
    (I.card : ℝ)^2*(∑ p ∈ U, d.w p) ≤ ∑ i ∈ I, ∑ j ∈ I, d.gram i j := by
  rw [d.first, Finset.mul_sum]
  calc
    _ = ∑ p ∈ U, d.w p * (∑ i ∈ I, d.sign p i)^2 := by
      apply Finset.sum_congr rfl
      intro p hp
      obtain ⟨a,he⟩ := fixed p hp
      have eqn : (∑ i ∈ I, d.sign p i) = (I.card : ℝ) * val a := by
        calc
          _ = ∑ _i ∈ I, val a := Finset.sum_congr rfl fun i hi => by rw [sign,he i hi]
          _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
      rw [eqn, mul_pow, sq (val a), val_mul, mul_one, mul_comm]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg sub
      fun p hp _ => mul_nonneg (d.pos p hp) (sq_nonneg _)

theorem projection (U : Finset ℕ) (I : Finset (Fin K)) (sub : U ⊆ d.S)
    (fixed : ∀ p ∈ U, ∃ a : Bool, ∀ i ∈ I, d.bit p i = a)
    (ht : 8192 ≤ I.card) {B : ℝ} (hb : 0 ≤ B)
    (off : ∀ i j, i ≠ j → d.gram i j ≤ B) :
    8192*((∑ p ∈ U, d.w p) - B) ≤ d.total := by
  have le := (d.fixed_lower U I sub fixed).trans (matrix_upper I d.gram hb d.diagonal off)
  have t : (8192:ℝ) ≤ (I.card : ℝ) := by exact_mod_cast ht
  have tp : 0 < (I.card : ℝ) := lt_of_lt_of_le (by norm_num : (0:ℝ) < 8192) t
  have k : (I.card : ℝ)*((∑ p ∈ U, d.w p)-B) ≤ d.total := by
    apply le_of_mul_le_mul_left _ tp
    nlinarith only [le]
  rcases le_total B (∑ p ∈ U, d.w p) with h|h
  · exact (mul_le_mul_of_nonneg_right t (sub_nonneg.mpr h)).trans k
  · exact (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (sub_nonpos.mpr h)).trans d.total_nonneg

end Chart
end RudinShort
