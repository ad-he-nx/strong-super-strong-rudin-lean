module

public import Rudin.Plus.Improve
public import Pivot.OddMiddleCenter

@[expose] public section

/-!
For odd steps use the centered estimate of Evan Sinclair Smith in
Pivot.OddMiddleCenter. The two Cauchy splits adapt Pivot.MiddleCenter.
The numerical certificates are shared with the even case.
-/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
noncomputable section
namespace RudinSmall.Plus.Support.OddSide
open RudinShort RudinCompanion RudinMiddle RudinWindow Finset

variable {K R a : ℕ}

theorem eighteen (r : RudinOddMiddle.Marks K R a) (lo : 101 ≤ K) (hi : K ≤ 219)
    (floor : 58644190679703485491635 ≤ R) : 18 ≤ R.primeFactors.card := by
  by_contra! h
  have sk : (R.primeFactors.card:ℝ) ≤ 17 := by exact_mod_cast (show R.primeFactors.card ≤ 17 by omega)
  have kl : (101:ℝ) ≤ K := by exact_mod_cast lo
  have low : 52 ≤ Real.log (R:ℝ) := by
    refine le_trans (low_log 58644190679703485491635 4 302 (by decide)
      (by decide +kernel) (by norm_num)) ?_
    exact Real.log_le_log (by positivity) (by exact_mod_cast floor)
  have high : Real.log (2*Y K) ≤ 11 :=
    fee_le (p:=36000) (by omega) hi (by decide)
      (high_log 36000 10 152 (by decide) (by decide) (by decide +kernel) (by norm_num))
  have L := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 52) low 2
  have H := pow_le_pow_left₀ (fee_nonneg r.many) high 2
  have p : 0 ≤ (K:ℝ)-1-R.primeFactors.card := by linarith only [kl,sk]
  have m1 := mul_le_mul_of_nonneg_left L (mul_nonneg (Nat.cast_nonneg (α:=ℝ) K) p)
  have m2 := mul_le_mul_of_nonneg_left H (mul_nonneg (Nat.cast_nonneg (α:=ℝ) R.primeFactors.card) (sq_nonneg ((K:ℝ)-1)))
  linarith only [r.full_bound,m1,m2,mul_le_mul_of_nonneg_right sk (sq_nonneg ((K:ℝ)-1)),
    mul_le_mul_of_nonneg_left sk (Nat.cast_nonneg (α:=ℝ) K),
    mul_le_mul_of_nonneg_left kl (Nat.cast_nonneg (α:=ℝ) K),kl]

theorem tailFour (r : RudinOddMiddle.Marks K R a) {U : Finset ℕ} (sub : U ⊆ R.primeFactors)
    (size : U.card + 4 = R.primeFactors.card) :
    (K:ℝ)*((K:ℝ)-1-R.primeFactors.card)*(∑ p ∈ U, weight R p)^2 ≤
      ((K:ℝ)-1)*((R.primeFactors.card:ℝ)-4)*((K:ℝ)-5)*(Real.log (2*Y K))^2 := by
  have left := cauchy (weight R) (R.primeFactors \ U)
  rw [Finset.sum_sdiff_eq_sub sub,Finset.sum_sdiff_eq_sub sub,
    Finset.card_sdiff_of_subset sub,show R.primeFactors.card-U.card=4 by omega,Nat.cast_ofNat] at left
  have right := cauchy (weight R) U
  have sz : (U.card:ℝ)+4 = R.primeFactors.card := by exact_mod_cast size
  rw [show (U.card:ℝ)=(R.primeFactors.card:ℝ)-4 by linarith only [sz]] at right
  have hk : 5 < (K:ℝ) := by exact_mod_cast (show 5<K by have := r.many; omega)
  have hs : (4:ℝ) ≤ R.primeFactors.card := by exact_mod_cast (show 4≤R.primeFactors.card by omega)
  exact tail_scalar hk hs r.centered left right

theorem elevenBound (r : RudinOddMiddle.Marks K R a) {U : Finset ℕ} (sub : U ⊆ R.primeFactors)
    (size : U.card + 11 = R.primeFactors.card) :
    (K:ℝ)*((K:ℝ)-1-R.primeFactors.card)*(∑ p ∈ U, weight R p)^2 ≤
      ((K:ℝ)-1)*((R.primeFactors.card:ℝ)-11)*((K:ℝ)-12)*(Real.log (2*Y K))^2 := by
  have left := cauchy (weight R) (R.primeFactors \ U)
  rw [Finset.sum_sdiff_eq_sub sub,Finset.sum_sdiff_eq_sub sub,
    Finset.card_sdiff_of_subset sub,show R.primeFactors.card-U.card=11 by omega,Nat.cast_ofNat] at left
  have right := cauchy (weight R) U
  have sz : (U.card:ℝ)+11 = R.primeFactors.card := by exact_mod_cast size
  rw [show (U.card:ℝ)=(R.primeFactors.card:ℝ)-11 by linarith only [sz]] at right
  have hk : 12 < (K:ℝ) := by exact_mod_cast (show 12<K by have := r.many; omega)
  have hs : (11:ℝ) ≤ R.primeFactors.card := by exact_mod_cast (show 11≤R.primeFactors.card by omega)
  exact tailEleven hk hs r.centered left right

theorem bound {K R a : ℕ} (r : RudinOddMiddle.Marks K R a) (hi : K ≤ 219) (many : 18 ≤ R.primeFactors.card) :
    K ≤ R.primeFactors.card + 4 := by
  by_contra! h
  let s := R.primeFactors.card
  have lo : 18 ≤ s := many
  have hk : s+5 ≤ K := by omega
  obtain ⟨hp,t,l,b⟩ := table ⟨s,by omega⟩ lo
  change 0 < product s at hp
  obtain ⟨U,hu,n,ge⟩ := subset_weight (R:=R) lo _ (Subset.refl _) rfl
  let w := ∑ p ∈ U, weight R p
  have hw : (4*(price s:ℝ))*unitCost ≤ w := minCost hp t ge
  have one := at_cost lo (le_refl (s+5)) hw l
  rw [Nat.cast_add,Nat.cast_ofNat] at one
  have two := at_cost lo (hk.trans hi) hw b
  rw [Nat.cast_ofNat] at two
  have a : (22:ℝ) ≤ (s:ℝ)+5 := by exact_mod_cast (show 22 ≤ s+5 by omega)
  have v := ends a (by exact_mod_cast hk : (s:ℝ)+5 ≤ K) (by exact_mod_cast hi)
    (by exact_mod_cast (show 4 ≤ s by omega)) one two
  have z : (K:ℝ)*((K:ℝ)-1-s)*w^2 ≤
      ((K:ℝ)-1)*((s:ℝ)-4)*((K:ℝ)-5)*(logWindow K)^2 := tailFour r hu n
  have p : 0 < (K:ℝ) := by exact_mod_cast (show 0<K by omega)
  have g : 0 ≤ (s:ℝ)-4 := sub_nonneg.mpr (by exact_mod_cast (show 4≤s by omega))
  have j : 0 ≤ (K:ℝ)-5 := sub_nonneg.mpr (by exact_mod_cast (show 5≤K by omega))
  linarith only [z,mul_lt_mul_of_pos_left v p,
    mul_nonneg (mul_nonneg g j) (sq_nonneg (logWindow K))]

theorem no_four {R s a b lo hi f g : ℕ} (r : RudinOddMiddle.Marks (s+4) R a)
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

theorem improve {K R a : ℕ} (r : RudinOddMiddle.Marks K R a) (lo : 25 ≤ K) (hi : K ≤ 219) (many : 18 ≤ R.primeFactors.card) :
    K ≤ R.primeFactors.card + 3 := by
  by_contra! h
  have := bound r hi many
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

end RudinSmall.Plus.Support.OddSide
end
