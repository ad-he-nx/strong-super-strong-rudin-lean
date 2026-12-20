module

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.GCD.BigOperators
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

@[expose] public section

/-! Elementary prime powers, logarithmic weights and two finite losses. -/

set_option autoImplicit false
noncomputable section
namespace RudinShort

def pp (q p : ℕ) : ℕ := p ^ q.factorization p
def weight (q p : ℕ) : ℝ := Real.log (pp q p : ℝ)

theorem pp_pos {q p : ℕ} (h : p ∈ q.primeFactors) : 0 < pp q p :=
  pow_pos (Nat.prime_of_mem_primeFactors h).pos _

theorem pp_lower {q p : ℕ} (h : p ∈ q.primeFactors) : p ≤ pp q p := by
  obtain ⟨hp,dvd,nz⟩ := Nat.mem_primeFactors.mp h
  exact Nat.le_of_dvd (pp_pos h) (Nat.dvd_ordProj_of_dvd nz hp dvd)

/-- Retain full prime powers. Coprimality combines their divisibilities. -/
theorem product_dvd {q z : ℕ} (S : Finset ℕ) (sub : S ⊆ q.primeFactors)
    (div : ∀ p ∈ S, pp q p ∣ z) : (∏ p ∈ S, pp q p) ∣ z := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S fresh ih =>
    have inP : p ∈ insert p S := Finset.mem_insert_self p S
    have inS (r : ℕ) (hr : r ∈ S) : r ∈ insert p S := Finset.mem_insert_of_mem hr
    have hS : S ⊆ q.primeFactors := fun r hr => sub (inS r hr)
    have cp : (pp q p).Coprime (∏ r ∈ S, pp q r) := by
      rw [Nat.coprime_prod_right_iff]
      intro r hr
      have ne : p ≠ r := fun e => fresh (e.symm ▸ hr)
      exact Nat.Coprime.pow _ _ ((Nat.coprime_primes
        (Nat.prime_of_mem_primeFactors (sub inP)) (Nat.prime_of_mem_primeFactors (hS hr))).mpr ne)
    rw [Finset.prod_insert fresh]
    exact cp.mul_dvd_of_dvd_of_dvd (div p inP) (ih hS (fun r hr => div r (inS r hr)))

theorem log_weights {q : ℕ} (S : Finset ℕ) (sub : S ⊆ q.primeFactors) :
    (∑ p ∈ S, weight q p) = Real.log ((∏ p ∈ S, pp q p : ℕ) : ℝ) := by
  have pos (p : ℕ) (hp : p ∈ S) : (pp q p : ℝ) ≠ 0 := by
    exact_mod_cast (pp_pos (sub hp)).ne'
  rw [Nat.cast_prod, Real.log_prod pos]
  rfl

theorem all_weights {q : ℕ} (hq : 0 < q) :
    (∑ p ∈ q.primeFactors, weight q p) = Real.log (q : ℝ) := by
  have prod : (∏ p ∈ q.primeFactors, pp q p) = q :=
    (Nat.prod_primeFactors_pow_factorization hq.ne').symm
  rw [log_weights _ (Finset.Subset.refl _), prod]

theorem weight_sum_le {q z : ℕ} (hz : 0 < z) (S : Finset ℕ)
    (sub : S ⊆ q.primeFactors) (div : ∀ p ∈ S, pp q p ∣ z) :
    (∑ p ∈ S, weight q p) ≤ Real.log (z : ℝ) := by
  have pos : 0 < ∏ p ∈ S, pp q p := Finset.prod_pos fun p hp => pp_pos (sub hp)
  rw [log_weights S sub]
  exact Real.log_le_log (by exact_mod_cast pos)
    (by exact_mod_cast Nat.le_of_dvd hz (product_dvd S sub div))

theorem weight_nonneg {q p : ℕ} (hp : p ∈ q.primeFactors) : 0 ≤ weight q p := by
  apply Real.log_nonneg
  exact_mod_cast (show 1 ≤ pp q p from pp_pos hp)

theorem weight_above {q p : ℕ} (hp : p ∈ q.primeFactors) (b : ℕ) (hb : 2^b ≤ p) :
    (b:ℝ)*0.693 ≤ weight q p := by
  have pow : (2:ℝ)^b ≤ (pp q p : ℝ) := by exact_mod_cast hb.trans (pp_lower hp)
  have le := Real.log_le_log (by positivity) pow
  rw [Real.log_pow] at le
  have lc : (0.693:ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
  exact (mul_le_mul_of_nonneg_left lc (Nat.cast_nonneg (α := ℝ) b)).trans le

/-- Only b distinct natural numbers can lie below b. -/
theorem finite_loss (S : Finset ℕ) (u v : ℕ → ℝ) (b : ℕ) (c : ℝ)
    (hc : 0 ≤ c) (lose : ∀ p ∈ S, u p ≤ v p + c)
    (keep : ∀ p ∈ S, b ≤ p → u p ≤ v p) :
    (∑ p ∈ S, u p) ≤ (∑ p ∈ S, v p) + (b:ℝ)*c := by
  let J := S.filter fun p => p < b
  have sub : J ⊆ Finset.range b := fun _ hp =>
    Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
  have card : J.card ≤ b := by simpa using Finset.card_le_card sub
  calc
    _ ≤ ∑ p ∈ S, (v p + if p < b then c else 0) := by
      apply Finset.sum_le_sum
      intro p hp
      by_cases lt : p < b
      · rw [ite_eq_left lt]
        exact lose p hp
      · rw [ite_eq_right lt, add_zero]
        exact keep p hp (le_of_not_gt lt)
    _ = (∑ p ∈ S, v p) + (J.card:ℝ)*c := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_right (by exact_mod_cast card) hc)

theorem weight_min {q : ℕ} (S : Finset ℕ) (sub : S ⊆ q.primeFactors) :
    2.772 * ((S.card : ℝ)-16) ≤ ∑ p ∈ S, weight q p := by
  have keep (p : ℕ) (hp : p ∈ S) (big : 16 ≤ p) : (2.772:ℝ) ≤ weight q p := by
    have w := weight_above (sub hp) 4 (by simpa using big)
    norm_num only [Nat.cast_ofNat] at w
    linarith only [w]
  have e := finite_loss S (fun _ => 2.772) (weight q) 16 2.772 (by norm_num)
    (fun p hp => le_add_of_nonneg_left (weight_nonneg (sub hp))) keep
  rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_ofNat] at e
  linarith only [e]

theorem weight_sq_min (q : ℕ) :
    6*(∑ p ∈ q.primeFactors, weight q p) ≤
    (∑ p ∈ q.primeFactors, (weight q p)^2) + 4608 := by
  have keep (p : ℕ) (hp : p ∈ q.primeFactors) (big : 512 ≤ p) :
      6*weight q p ≤ (weight q p)^2 := by
    have w := weight_above hp 9 (by simpa using big)
    norm_num only [Nat.cast_ofNat] at w
    have six : 6 ≤ weight q p := by linarith only [w]
    simpa only [sq] using mul_le_mul_of_nonneg_right six (weight_nonneg hp)
  have e := finite_loss q.primeFactors (fun p => 6*weight q p) (fun p => weight q p ^ 2)
    512 9 (by norm_num) (fun p _ => by nlinarith only [sq_nonneg (weight q p-3)]) keep
  rw [← Finset.mul_sum, Nat.cast_ofNat] at e
  linarith only [e]

theorem period_large {q : ℕ} (hq : 0 < q) (big : 7100 < Real.log (q:ℝ)) :
    16*((2:ℕ)^q.primeFactors.card)^2 < q := by
  let s := q.primeFactors.card
  have lo : 2.772*((s:ℝ)-16) ≤ Real.log (q:ℝ) :=
    (weight_min q.primeFactors (Finset.Subset.refl _)).trans_eq (all_weights hq)
  have cap : Real.log ((16:ℝ)*((2:ℝ)^s)^2) < Real.log (q:ℝ) := by
    have e : (16:ℝ)*((2:ℝ)^s)^2 = (2:ℝ)^(4+s*2) := by
      rw [pow_add,pow_mul]
      norm_num
    rw [e, Real.log_pow]
    have w := mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le
      (Nat.cast_nonneg (α := ℝ) (4+s*2))
    push_cast at w ⊢
    linarith only [w,lo,big]
  have lt := (Real.log_lt_log_iff (by positivity) (by positivity)).mp cap
  exact_mod_cast lt

end RudinShort
