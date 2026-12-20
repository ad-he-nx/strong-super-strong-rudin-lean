module

public import Pivot.PrimeWords
public import Pivot.CompanionBands
public import Pivot.CompanionPrimes

@[expose] public section

/-!
Two uses of the same square completion. The second bounds the number
of prime divisors strongly enough for the projected class argument.
-/
set_option autoImplicit false
noncomputable section
namespace RudinCompanion
open RudinShort

theorem completion {k W S y B b : ℝ} (hk : 1 < k) (hw : 0 ≤ W)
    (h : W ≤ b*(k-1))
    (two : k^2*(S+y^2) ≤ k*(W+y)^2 + k^2*B^2) :
    S ≤ b*W + B^2 := by
  have hp : 0 < k := by linarith only [hk]
  have hm : 0 < k-1 := by linarith only [hk]
  have one : k*(S+y^2) ≤ (W+y)^2 + k*B^2 := by
    apply le_of_mul_le_mul_left _ hp
    nlinarith only [two]
  have a := mul_le_mul_of_nonneg_left h (mul_nonneg hp.le hw)
  have c := mul_le_mul_of_nonneg_left one hm.le
  apply le_of_mul_le_mul_left _ (mul_pos hp hm)
  nlinarith only [a,c,sq_nonneg (W-(k-1)*y)]

theorem centered {K m N q a : ℕ} (r : Row K N q a)
    (top : K < 2^(m+1)) {b : ℝ}
    (h : r.chart.total ≤ b*((K:ℝ)-1)) :
    r.chart.squares ≤ b*r.chart.total + (budget m)^2 := by
  let y := shift q N a
  let d := r.chart
  have u := matrix_upper Finset.univ (fun i j => (d.gram i j + y)^2)
    (z := (d.total+y)^2) (sq_nonneg (budget m))
    (fun i => by rw [d.diagonal]) (fun i j hne =>
      sq_le_sq' (r.off top i j hne).1 (r.off top i j hne).2)
  rw [Finset.card_univ, Fintype.card_fin] at u
  have hk : 1 < K := by have := r.many; omega
  exact completion (by exact_mod_cast hk) d.total_nonneg h
    ((d.center_lower (shift_nonneg r.step r.length_pos)).trans u)

theorem prime_loss (q : ℕ) (u v : ℕ → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (lose : ∀ p ∈ q.primeFactors, u p ≤ v p + c)
    (keep : ∀ p ∈ q.primeFactors, 64 ≤ p → u p ≤ v p) :
    (∑ p ∈ q.primeFactors, u p) ≤ (∑ p ∈ q.primeFactors, v p) + 18*c := by
  let J := q.primeFactors.filter (· < 64)
  have card : J.card ≤ 18 := (small_primes q 64).trans_eq count64
  calc
    _ ≤ ∑ p ∈ q.primeFactors, (v p + if p < 64 then c else 0) := by
      apply Finset.sum_le_sum
      intro p hp
      by_cases lt : p < 64
      · rw [ite_eq_left lt]
        exact lose p hp
      · rw [ite_eq_right lt, add_zero]
        exact keep p hp (le_of_not_gt lt)
    _ = (∑ p ∈ q.primeFactors, v p) + (J.card:ℝ)*c := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_right (by exact_mod_cast card) hc)

theorem high_weight {q p : ℕ} (hp : p ∈ q.primeFactors) (large : 64 ≤ p) :
    4.15 ≤ weight q p := by
  have u := weight_above hp 6 (by simpa using large)
  norm_num only [Nat.cast_ofNat] at u
  linarith only [u]

theorem first_square {K N q a : ℕ} (r : Row K N q a) :
    4.1 * r.chart.total ≤ r.chart.squares + 76 := by
  have x := prime_loss q (fun p => 4.1 * weight q p) (fun p => weight q p ^ 2)
    (2.05 ^ 2) (by norm_num) (fun p _ => by nlinarith only [sq_nonneg (weight q p-2.05)])
    (fun p hp large => by
      have w : 4.1 ≤ weight q p := le_trans (by norm_num) (high_weight hp large)
      simpa only [sq] using mul_le_mul_of_nonneg_right w (weight_nonneg hp))
  rw [← Finset.mul_sum] at x
  exact x.trans (add_le_add le_rfl (by norm_num))

theorem second_square {K N q a : ℕ} (r : Row K N q a) :
    15 * (q.primeFactors.card:ℝ) + 0.5*r.chart.total ≤ r.chart.squares + 272 := by
  have x := prime_loss q (fun p => 15 + 0.5 * weight q p) (fun p => weight q p ^ 2)
    (15.0625) (by norm_num) (fun p _ => by nlinarith only [sq_nonneg (weight q p-0.25)])
    (fun p hp large => by
      have w := high_weight hp large
      nlinarith only [w, mul_le_mul_of_nonneg_right w (weight_nonneg hp)])
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum,
      mul_comm _ (15:ℝ)] at x
  exact x.trans (add_le_add le_rfl (by norm_num))

theorem support_cut {K m h d N q a : ℕ} (r : Row K N q a) (b : Band K m h d)
    (cap : r.chart.total ≤ 3.6*((K:ℝ)-1)) :
    15*q.primeFactors.card < 6*h*d^2 := by
  have one := centered r b.top cap
  have tiny : budget m ^ 2 < 2*((m:ℝ)+3)^2 := by
    unfold budget
    nlinarith only [sq_pos_of_pos (by positivity : (0:ℝ) < (m:ℝ)+3)]
  have narrow : r.chart.total ≤ 0.5*((K:ℝ)-1) := by
    have cut : 2*(4*((m:ℝ)+3)^2+152)+1 < (K:ℝ) := by exact_mod_cast b.small
    linarith only [one,tiny,cut,first_square r]
  have two := centered r b.top narrow
  have u : 15*(q.primeFactors.card:ℝ) < 2*((m:ℝ)+3)^2 + 272 := by
    linarith only [two,tiny,second_square r]
  exact lt_of_lt_of_le (by exact_mod_cast u) b.support

end RudinCompanion
