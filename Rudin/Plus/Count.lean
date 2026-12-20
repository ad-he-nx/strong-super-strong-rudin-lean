module

public import Rudin.Plus.Weight

@[expose] public section

/-! The numerical table in Support gives a bound for the number of
distinct prime divisors as a function of the number of square hits. -/
namespace RudinSmall.Plus.Support
open RudinShort RudinCompanion RudinMiddle RudinWindow Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
variable {s k : ℕ} {w : ℝ}

def unitCost := Real.log 2/32

theorem unitPos : 0 < unitCost := div_pos (Real.log_pos (by norm_num)) (by norm_num)

theorem minCost (hp : 0 < product s) (h : 2 ^ price s ≤ product s ^ 8)
    (hw : Real.log (product s : ℝ) ≤ w) :
    (4*(price s:ℝ))*unitCost ≤ w := by
  have t := Real.log_le_log (by positivity : 0 < (2:ℝ)^price s)
    (show (2:ℝ)^price s ≤ (product s:ℝ)^8 by exact_mod_cast h)
  rw [Real.log_pow,Real.log_pow,Nat.cast_ofNat] at t
  unfold unitCost
  linarith only [t,hw]

theorem maxCost (h : 22 ≤ k) (t : cut k ^ 32 ≤ 2 ^ fee k) :
    logWindow (k:ℝ) ≤ (fee k:ℝ)*unitCost := by
  have hk : 0 < k := by omega
  have hi : 3*k^2 ≤ 4*cut k := by unfold cut;omega
  have hpos : 0 < cut k := by
    have := Nat.mul_pos (by decide : 0<3) (pow_pos hk 2)
    omega
  have l := Real.log_le_log (by positivity : 0 < (cut k:ℝ)^32)
    (show (cut k:ℝ)^32 ≤ (2:ℝ)^fee k by exact_mod_cast t)
  rw [Real.log_pow,Real.log_pow,Nat.cast_ofNat] at l
  have u : 3*(k:ℝ)^2 ≤ 4*cut k := by exact_mod_cast hi
  unfold logWindow unitCost
  apply le_trans (Real.log_le_log (by positivity)
    (show 2*(3*(k:ℝ)^2/8) ≤ (cut k:ℝ) by linarith only [u]))
  linarith only [l]

theorem at_cost (hs : 18 ≤ s) (hk : s+5 ≤ k)
    (hw : (4*(price s:ℝ))*unitCost ≤ w) (t : At s k) :
    ((s:ℝ)-4)*((k:ℝ)-5)*(logWindow k)^2 < ((k:ℝ)-1-s)*w^2 := by
  have hsr : (18:ℝ) ≤ s := by exact_mod_cast hs
  have hkr : (s:ℝ)+5 ≤ k := by exact_mod_cast hk
  have kl : (22:ℝ) ≤ k := by linarith only [hsr,hkr]
  have low := pow_le_pow_left₀ (logWindow_pos kl) (maxCost (by omega) t.1) 2
  have up : (4*(price s:ℝ)*unitCost)^2 ≤ w^2 :=
    pow_le_pow_left₀ (by have := unitPos;positivity) hw 2
  have cmp : ((s-4:ℕ):ℝ)*((k-5:ℕ):ℝ)*(fee k:ℝ)^2 <
      ((k-1-s:ℕ):ℝ)*(4*(price s:ℝ))^2 := by exact_mod_cast t.2
  rw [Nat.cast_sub (by omega : 4 ≤ s),Nat.cast_sub (by omega : 5 ≤ k),
    Nat.cast_sub (by omega : s ≤ k-1),Nat.cast_sub (by omega : 1 ≤ k)] at cmp
  norm_num only [Nat.cast_ofNat,Nat.cast_one] at cmp
  have x := mul_lt_mul_of_pos_right cmp (pow_pos unitPos 2)
  have f : 0 ≤ ((s:ℝ)-4)*((k:ℝ)-5) :=
    mul_nonneg (by linarith only [hsr]) (by linarith only [kl])
  have g : 0 ≤ (k:ℝ)-1-s := by linarith only [hkr]
  linarith only [x,mul_le_mul_of_nonneg_left low f,mul_le_mul_of_nonneg_left up g]

theorem bound {K R a : ℕ} (r : Marks K R a) (hi : K ≤ 219) :
    K ≤ R.primeFactors.card + 4 := by
  by_contra! h
  let s := R.primeFactors.card
  have lo : 18 ≤ s := r.eighteen hi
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
      ((K:ℝ)-1)*((s:ℝ)-4)*((K:ℝ)-5)*(logWindow K)^2 := r.tail_bound hu n
  have p : 0 < (K:ℝ) := by exact_mod_cast (show 0<K by omega)
  have g : 0 ≤ (s:ℝ)-4 := sub_nonneg.mpr (by exact_mod_cast (show 4≤s by omega))
  have j : 0 ≤ (K:ℝ)-5 := sub_nonneg.mpr (by exact_mod_cast (show 5≤K by omega))
  linarith only [z,mul_lt_mul_of_pos_left v p,
    mul_nonneg (mul_nonneg g j) (sq_nonneg (logWindow K))]

end
end RudinSmall.Plus.Support
