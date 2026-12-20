module

public import Pivot.PrimeWords
public import Pivot.CompanionPrimes

@[expose] public section

/-! The full-word bucket injection from PT2 with the strict rank inequality. -/
set_option autoImplicit false
noncomputable section
namespace RudinCompanion
open RudinShort

theorem period {q : ℕ} (large : 6144 ≤ q) :
    6*((2:ℕ)^q.primeFactors.card)^2 ≤ q := by
  let s := q.primeFactors.card
  have hq : 0 < q := by omega
  by_cases low : s ≤ 5
  · exact (Nat.mul_le_mul_left 6 (Nat.pow_le_pow_left
      (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) low) 2)).trans large
  have six : (6:ℝ) ≤ s := by exact_mod_cast (show 6 ≤ s by omega)
  have base := replacement (B:=16) (by decide) (Finset.Subset.refl q.primeFactors)
    (fun p _ => Nat.zero_le p)
  rw [all_weights hq,count16,Nat.cast_ofNat,Nat.cast_ofNat,show (16:ℝ)=2^4 by norm_num,Real.log_pow] at base
  have minimum := Real.log_le_log (by positivity : (0:ℝ) < 6*(4:ℝ)^6)
    (show (6:ℝ)*4^6 ≤ ((∏ p ∈ slab 0 16, p : ℕ):ℝ) by exact_mod_cast product16)
  rw [Real.log_mul (by norm_num) (by norm_num),show (4:ℝ)=2^2 by norm_num,
    Real.log_pow, Real.log_pow] at minimum
  have pos : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have le : Real.log (6*((2:ℝ)^s)^2) ≤ Real.log (q:ℝ) := by
    rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow,Real.log_pow]
    norm_num only [Nat.cast_ofNat] at base minimum ⊢
    change ((s:ℝ) - 6) * (4*Real.log 2) + _ ≤ _ at base
    linarith only [base,minimum,mul_le_mul_of_nonneg_right six pos]
  exact_mod_cast (Real.log_le_log_iff (by positivity) (by positivity)).mp le

theorem buckets {q R K N x : ℕ} (hq : 0 < q)
    (large : 6*R^2 ≤ q) (width : 8*N < 3*K^2) (span : x^2 ≤ 4*q*N)
    (count : K ≤ R*(x/q+1)) : K ≤ R := by
  by_contra! lt
  let t := x/q
  change K ≤ R*(t+1) at count
  have ht : 0 < t := by
    apply Nat.pos_of_ne_zero
    intro zero
    rw [zero,zero_add,mul_one] at count
    exact lt.not_ge count
  have tall : K ≤ 2*R*t := count.trans (by
    have mul := Nat.mul_le_mul_left R (show 1 ≤ t from ht)
    nlinarith only [mul])
  have pay : q*t ≤ x := Nat.mul_div_le x q
  have sq := (Nat.pow_le_pow_left pay 2).trans span
  have len := width.trans_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left tall 2))
  have bound := Nat.mul_le_mul_right (q*t^2) large
  have gt := Nat.mul_lt_mul_of_pos_left len hq
  nlinarith only [sq,gt,bound]

theorem full_count {K N q a : ℕ} (r : Row K N q a)
    (large : 6144 ≤ q) (width : 8*N < 3*K^2) :
    K ≤ 2^q.primeFactors.card := by
  have count := Fintype.card_le_of_injective _ r.unique
  simp only [Fintype.card_fin,Fintype.card_prod,Fintype.card_fun,
    Fintype.card_bool,Fintype.card_coe] at count
  have span : r.height r.hi ^ 2 ≤ 4*q*N := by
    unfold Row.height
    nlinarith only [r.range_sq (r.below r.hi)]
  exact buckets r.step (period large) width span count

end RudinCompanion
