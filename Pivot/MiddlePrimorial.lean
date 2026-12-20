module

public import Pivot.MiddleShortPeriod

@[expose] public section

/-! An elementary bound on the largest member of a finite set of
primes and Kravatskiy's primorial estimate. -/
set_option autoImplicit false
noncomputable section
namespace RudinMiddle
open RudinShort RudinCompanion

theorem largest {R p : ℕ} (V : Finset ℕ) (sub : V ⊆ R.primeFactors)
    (upper : ∀ i ∈ V, i≤p) : 3*V.card ≤ p+5 := by
  let U := V.filter (fun i => ¬i<4)
  have form (i : ℕ) (hi : i ∈ U) : 4 ≤ i ∧ i % 2=1 ∧ ¬3 ∣ i := by
    obtain ⟨mem,h⟩ := Finset.mem_filter.mp hi
    have prime := Nat.prime_of_mem_primeFactors (sub mem)
    refine ⟨by omega,prime.eq_two_or_odd.resolve_left (by omega),?_⟩
    intro dv
    have eq := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) prime).mp dv
    omega
  have small : (V.filter (· < 4)).card ≤ 2 :=
    (Finset.card_le_card (slab_subset (B:=4) sub (fun i _ => Nat.zero_le i))).trans (by decide)
  have count : U.card ≤ (Finset.range ((p-1)/3)).card := by
    apply Finset.card_le_card_of_injOn (fun i => i/3-1)
    · intro i hi
      apply Finset.mem_range.mpr
      have := upper i (Finset.mem_filter.mp hi).1
      change i/3-1 < (p-1)/3
      obtain ⟨lo,_,ndv⟩ := form i hi
      omega
    · intro i hi j hj e
      change i/3-1=j/3-1 at e
      obtain ⟨a,b,c⟩ := form i hi
      obtain ⟨u,v,w⟩ := form j hj
      omega
  have trivial (zero : p=0) : V = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro i hi
    have := upper i hi
    have := (Nat.prime_of_mem_primeFactors (sub hi)).pos
    omega
  by_cases zero : p = 0
  · simp [trivial zero]
  rw [Finset.card_range] at count
  have n : (V.filter (· < 4)).card + U.card = V.card :=
    V.card_filter_add_card_filter_not (· < 4)
  omega

theorem log_step {s p : ℝ} (low : 20 ≤ s) (high : 3*(s+1) ≤ p+5) :
    (s+1)*Real.log (s+1) ≤ s*Real.log s + Real.log p := by
  have pos : 0 < s := by linarith only [low]
  have gr := RudinWindow.tangent (show 0<s+1 by positivity) pos
  have diff : s*Real.log (s+1) ≤ s*Real.log s + 1 := by
    have e := mul_le_mul_of_nonneg_left gr pos.le
    rw [mul_add,mul_sub,mul_div_cancel₀ _ pos.ne'] at e
    linarith only [e]
  have scale : Real.exp 1*(s+1) ≤ p := by
    linarith only [high,low,
      mul_le_mul_of_nonneg_right Real.exp_one_lt_d9.le (show 0≤s+1 by positivity)]
  have price := Real.log_le_log (by positivity : 0<Real.exp 1*(s+1)) scale
  rw [Real.log_mul (Real.exp_pos _).ne' (by positivity),Real.log_exp] at price
  linarith only [price,diff]

set_option maxRecDepth 4096 in
theorem prime_estimate {R s : ℕ} (many : 20≤s) (V : Finset ℕ)
    (sub : V ⊆ R.primeFactors) (size : V.card=s) :
    (s:ℝ)*Real.log (s:ℝ) ≤ ∑ p ∈ V, weight R p := by
  induction s, many using Nat.le_induction generalizing V with
  | base =>
    have h := replacement (B:=72) (A:=0) (by decide) sub (fun _ _ => Nat.zero_le _)
    rw [show (slab 0 72).card=20 by decide +kernel,size,sub_self,zero_mul,zero_add] at h
    have lo : (20:ℕ)^20 ≤ ∏ p ∈ slab 0 72, p := by decide +kernel
    have v := Real.log_le_log (by positivity : (0:ℝ)<20^20)
      (show (20:ℝ)^20 ≤ ((∏ p ∈ slab 0 72, p:ℕ):ℝ) by exact_mod_cast lo)
    rw [Real.log_pow,Nat.cast_ofNat] at v
    rw [Nat.cast_ofNat]
    exact v.trans h
  | succ s many ih =>
    have ne : V.Nonempty := Finset.card_pos.mp (by omega)
    let p := V.max' ne
    have mem : p ∈ V := V.max'_mem ne
    have max : 3*(s+1) ≤ p+5 := by rw [←size]; exact largest V sub (fun _ h => V.le_max' _ h)
    have f := ih (V.erase p) ((V.erase_subset p).trans sub)
      (by rw [Finset.card_erase_of_mem mem,size]; omega)
    have lp := Real.log_le_log (by exact_mod_cast (Nat.prime_of_mem_primeFactors (sub mem)).pos :
      0 < (p:ℝ)) (show (p:ℝ) ≤ pp R p by exact_mod_cast pp_lower (sub mem))
    have fee : Real.log (p:ℝ) ≤ weight R p := lp
    have step := log_step (by exact_mod_cast many : (20:ℝ)≤s)
      (by exact_mod_cast max : 3*((s:ℝ)+1) ≤ p+5)
    rw [Nat.cast_succ,←V.add_sum_erase _ mem]
    linarith only [step,f,fee]

theorem weight_minimum {R : ℕ} (pos : 0<R) (many : 20≤R.primeFactors.card) :
    (R.primeFactors.card:ℝ)*Real.log (R.primeFactors.card:ℝ) ≤ Real.log (R:ℝ) :=
  (prime_estimate many _ (Finset.Subset.refl _) rfl).trans_eq (all_weights pos)

end RudinMiddle
