module

public import Rudin.Plus.Eleven

@[expose] public section

/-! Complete the eleven-prime estimate. Six choices of the upper
endpoint in the prime replacement inequality cover the full range. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
noncomputable section
namespace RudinSmall.Plus.Support
open RudinShort RudinCompanion RudinMiddle RudinWindow Finset

theorem floorEight {a t : ℕ} (h : 2^a ≤ t^8) :
    4*(a:ℝ)*unitCost ≤ Real.log (t:ℝ) := by
  have c := Real.log_le_log (by positivity : 0 < (2:ℝ)^a)
    (show (2:ℝ)^a ≤ (t:ℝ)^8 by exact_mod_cast h)
  rw [Real.log_pow,Real.log_pow,Nat.cast_ofNat] at c
  unfold unitCost
  linarith only [c]

theorem band_cost {R s b lo hi f g : ℕ} (lb : 21 ≤ s)
    (sl : lo ≤ s) (_su : s ≤ hi) (ss : R.primeFactors.card=s)
    (test : lowerTest b lo hi f g) :
    ∃ U ⊆ R.primeFactors, U.card+11=s ∧
      4*((f+(s-lo)*g:ℕ):ℝ)*unitCost ≤ ∑ p ∈ U, weight R p := by
  obtain ⟨len,prod,hb,each,_⟩ := test
  obtain ⟨U,sub,sz,large⟩ := outside (q:=R) (A:=37) (h:=s-11)
    (by rw [show (slab 0 37).card=11 by decide +kernel];omega)
  have c : ((U.card:ℝ) - ((strip 35 b).card:ℝ)) * Real.log b +
      Real.log ((∏ p ∈ strip 35 b, p:ℕ):ℝ) ≤ ∑ p ∈ U, weight R p := by
    refine le_trans (stripPrice hb (S:=U) ?_) ?_
    · intro p hp
      exact ⟨Nat.prime_of_mem_primeFactors (sub hp),(by decide : 35≤37).trans (large _ hp)⟩
    · apply Finset.sum_le_sum
      intro p hp
      apply Real.log_le_log
      · exact_mod_cast (Nat.prime_of_mem_primeFactors (sub hp)).pos
      · exact_mod_cast pp_lower (sub hp)
  have lens : (U.card:ℝ)-((strip 35 b).card:ℝ) = ((s-lo:ℕ):ℝ) := by
    have e : U.card = (s-lo)+(strip 35 b).card := by omega
    rw [e,Nat.cast_add,add_sub_cancel_right]
  rw [lens] at c
  have v := mul_le_mul_of_nonneg_left (floorEight each) (Nat.cast_nonneg (α:=ℝ) (s-lo))
  refine ⟨U,sub,by omega,?_⟩
  rw [Nat.cast_add,Nat.cast_mul]
  linarith only [floorEight prod,c,v]

theorem no_four {R s a b lo hi f g : ℕ} (r : Marks (s+4) R a)
    (lb : 21 ≤ s) (ub : s ≤ 215) (ss : R.primeFactors.card=s)
    (test : lowerTest b lo hi f g) (sl : lo ≤ s) (su : s ≤ hi) : False := by
  obtain ⟨U,sub,sz,large⟩ := band_cost lb sl su ss test
  let k := s+4
  let w := ∑ p ∈ U, weight R p
  let t := f+(s-lo)*g
  have tail : (k:ℝ)*3*w^2 ≤
      ((k:ℝ)-1)*((s:ℝ)-11)*((k:ℝ)-12)*(logWindow k)^2 := by
    have h := elevenBound r sub (by omega)
    rw [ss,show ((s+4:ℕ):ℝ)-1-s=3 by push_cast;ring] at h
    exact h
  have d : cut k ^ 32 ≤ 2 ^ fee k ∧
      (k-1)*(s-11)*(k-12)*fee k^2 < k*3*(4*t)^2 :=
    test.2.2.2.2 ⟨s,by omega⟩ sl su
  have kl : 25 ≤ k := by unfold k;omega
  have kr : (25:ℝ) ≤ k := by exact_mod_cast kl
  have sr : (21:ℝ) ≤ s := by exact_mod_cast lb
  have low := pow_le_pow_left₀ (logWindow_pos (by linarith only [kr] : (22:ℝ)≤k))
    (maxCost (by omega) d.1) 2
  have up : (4*(t:ℝ)*unitCost)^2 ≤ w^2 :=
    pow_le_pow_left₀ (by have := unitPos;positivity) large 2
  have comp : ((k-1:ℕ):ℝ)*((s-11:ℕ):ℝ)*((k-12:ℕ):ℝ)*(fee k:ℝ)^2 <
      (k:ℝ)*3*(4*(t:ℝ))^2 := by exact_mod_cast d.2
  rw [Nat.cast_sub (by omega : 1 ≤ k),Nat.cast_sub (by omega : 11 ≤ s),
    Nat.cast_sub (by omega : 12 ≤ k)] at comp
  norm_num only [Nat.cast_ofNat,Nat.cast_one] at comp
  have x := mul_lt_mul_of_pos_right comp (pow_pos unitPos 2)
  have h : 0 ≤ ((k:ℝ)-1)*((s:ℝ)-11)*((k:ℝ)-12) :=
    mul_nonneg (mul_nonneg (by linarith only [kr]) (by linarith only [sr])) (by linarith only [kr])
  linarith only [tail,x,mul_le_mul_of_nonneg_left low h,
    mul_le_mul_of_nonneg_left up (by positivity : 0 ≤ (k:ℝ)*3)]

theorem improve {K R a : ℕ} (r : Marks K R a) (lo : 25 ≤ K) (hi : K ≤ 219) :
    K ≤ R.primeFactors.card + 3 := by
  by_contra! h
  have := bound r hi
  have eq : K = R.primeFactors.card + 4 := by omega
  subst K
  let s := R.primeFactors.card
  have lb : 21 ≤ s := by omega
  have ub : s ≤ 215 := by omega
  obtain ⟨l,m,n,o,p,q⟩ := limits
  by_cases a1 : s ≤ 29
  · exact no_four r lb ub rfl l lb a1
  by_cases a2 : s ≤ 46
  · exact no_four r lb ub rfl m (by omega) a2
  by_cases a3 : s ≤ 75
  · exact no_four r lb ub rfl n (by omega) a3
  by_cases a4 : s ≤ 113
  · exact no_four r lb ub rfl o (by omega) a4
  by_cases a5 : s ≤ 169
  · exact no_four r lb ub rfl p (by omega) a5
  exact no_four r lb ub rfl q (by omega) ub

end RudinSmall.Plus.Support
end
