module

public import Rudin.Plus.Count
public import Pivot.WindowPrimeList

@[expose] public section

/-!
Adapted from Evan Sinclair Smith, Pivot.MiddleCenter (Apache-2.0).
Use the interval certificates and replacement method of Pivot.WindowPrimeList.
Apply the centered inequality after setting aside eleven prime powers.
When the gap between the hit count and support is exactly four the
integer comparisons below exclude every hit count from 25 through 219.
-/
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 15000
noncomputable section
namespace RudinSmall.Plus.Support
open RudinShort RudinCompanion RudinMiddle RudinWindow Finset

theorem tailEleven {k s S W V B C : ℝ} (hk : 12 < k) (hs : 11 ≤ s)
    (cen : k*((k-1)*S-W^2) ≤ (k-1)^2*B^2)
    (left : (W-V)^2 ≤ 11*(S-C)) (right : V^2 ≤ (s-11)*C) :
    k*(k-1-s)*V^2 ≤ (k-1)*(s-11)*(k-12)*B^2 := by
  have pk : 0 < k := by linarith only [hk]
  have one : 0 < k-1 := by linarith only [hk]
  have five := sub_pos.mpr hk
  have four := sub_nonneg.mpr hs
  have comp : (k-12)*W^2 ≤ (k-1)*(k-12)*(S-C)+(k-1)*V^2 := by
    linarith only [mul_le_mul_of_nonneg_left left (mul_nonneg one.le five.le),
      sq_nonneg ((k-12)*W-(k-1)*V)]
  have raw : (k-1)*(k-1-s)*V^2 ≤ (s-11)*(k-12)*((k-1)*S-W^2) := by
    linarith only [mul_le_mul_of_nonneg_left comp four,
      mul_le_mul_of_nonneg_left right (mul_nonneg one.le five.le)]
  apply le_of_mul_le_mul_left _ one
  linarith only [mul_le_mul_of_nonneg_left raw pk.le,
    mul_le_mul_of_nonneg_left cen (mul_nonneg four five.le)]

variable {K R a : ℕ} (r : Marks K R a)
include r in
theorem elevenBound {U : Finset ℕ} (sub : U ⊆ R.primeFactors)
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

theorem stripPrice {S : Finset ℕ} {B : ℕ} (hb : 0 < B)
    (ps : ∀ p ∈ S, p.Prime ∧ 35 ≤ p) :
    ((S.card:ℝ) - ((strip 35 B).card:ℝ)) * Real.log B +
    Real.log ((∏ p ∈ strip 35 B, p : ℕ):ℝ) ≤ ∑ p ∈ S, Real.log (p:ℝ) := by
  have sub : S.filter (· < B) ⊆ strip 35 B := by
    intro p hp
    obtain ⟨mem,lt⟩ := Finset.mem_filter.mp hp
    exact strip_prime (ps p mem).2 lt (ps p mem).1
  let c := Real.log (B:ℝ)
  have step : (∑ p ∈ S, (c - Real.log (p:ℝ))) ≤
      ∑ p ∈ strip 35 B, (c - Real.log (p:ℝ)) := by
    calc
      _ ≤ ∑ p ∈ S.filter (· < B), (c - Real.log (p:ℝ)) := by
        rw [Finset.sum_filter]
        apply Finset.sum_le_sum
        intro p _
        by_cases small : p < B
        · rw [ite_eq_left small]
        · rw [ite_eq_right small]
          exact sub_nonpos.mpr (Real.log_le_log (by exact_mod_cast hb)
            (by exact_mod_cast le_of_not_gt small))
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg sub (by
        intro p hp _
        have ep := strip_range hp
        have p0 : 0 < p := by omega
        exact sub_nonneg.mpr (Real.log_le_log (by exact_mod_cast p0)
          (by exact_mod_cast ep.2.le)))
  have pos (p : ℕ) (hp : p ∈ strip 35 B) : (p:ℝ) ≠ 0 := by
    have low := (strip_range hp).1
    exact_mod_cast (show p ≠ 0 by omega)
  rw [Nat.cast_prod,Real.log_prod pos]
  simp only [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul] at step
  unfold c at step
  linarith only [step]

def measures (b lo hi f g : ℕ) : Prop :=
  0 < b ∧ 2 ^ g ≤ b^8 ∧
  ∀ i : Fin 216, lo ≤ i.val → i.val ≤ hi →
    let s := i.val
    let k := s+4
    cut k ^ 32 ≤ 2 ^ fee k ∧
    (k-1)*(s-11)*(k-12)*fee k^2 < k*3*(4*(f+(s-lo)*g))^2

instance (b lo hi f g : ℕ) : Decidable (measures b lo hi f g) := by
  unfold measures; infer_instance

def lowerTest (b lo hi f g : ℕ) : Prop :=
  (strip 35 b).card + 11 = lo ∧
  2 ^ f ≤ (∏ p ∈ strip 35 b, p)^8 ∧ measures b lo hi f g

theorem part79 : Block 67 79 3 347261 := by
  unfold Block
  decide +kernel

theorem below79 : Block 35 79 10 203079283326684719 :=
  b35.join part79 (by decide) (by decide)

theorem test79 : lowerTest 79 21 29 459 50 := by
  unfold lowerTest
  rw [below79.1,below79.2]
  exact ⟨by decide,by decide +kernel,by decide +kernel⟩

theorem part127 : Block 99 127 5 13710311357 := by
  unfold Block
  decide +kernel

theorem below127 : Block 35 127 19 157608582926420313431177623995087823 :=
  (b35.join b67 (by decide) (by decide)).join part127 (by decide) (by decide)

theorem test127 : lowerTest 127 30 46 935 55 := by
  unfold lowerTest
  rw [below127.1,below127.2]
  exact ⟨by decide,by decide +kernel,by decide +kernel⟩

theorem part223 : Block 195 223 3 8271833 := by
  unfold Block
  decide +kernel

theorem below223 : Block 35 223 36 8205921065153164759747393879364921394357021871073591843413739727866988007 :=
  ((((b35.join b67 (by decide) (by decide)).join b99 (by decide) (by decide)).join b131 (by decide) (by decide)).join b163 (by decide) (by decide)).join part223 (by decide) (by decide)

theorem test223 : lowerTest 223 47 75 1937 62 := by
  unfold lowerTest
  rw [below223.1,below223.2]
  exact ⟨by decide,by decide +kernel,by decide +kernel⟩

theorem part389 : Block 387 389 0 1 := by
  unfold Block
  decide +kernel

theorem below389 : Block 35 389 65 3283869619403435908546457827035521597430653768756171321229555539465898661425301936716822713902837562874218309260149036722516624970040726315325801 :=
  ((((((((((b35.join b67 (by decide) (by decide)).join b99 (by decide) (by decide)).join b131 (by decide) (by decide)).join b163 (by decide) (by decide)).join b195 (by decide) (by decide)).join b227 (by decide) (by decide)).join b259 (by decide) (by decide)).join b291 (by decide) (by decide)).join b323 (by decide) (by decide)).join b355 (by decide) (by decide)).join part389 (by decide) (by decide)

theorem test389 : lowerTest 389 76 113 3840 68 := by
  unfold lowerTest
  rw [below389.1,below389.2]
  exact ⟨by decide,by decide +kernel,by decide +kernel⟩

theorem part631 : Block 611 631 3 234118799 := by
  unfold Block
  decide +kernel

theorem below631 : Block 35 631 103 13453884445588157383915753389873981847132750506576387316419239333363650501175170410127522983581337220497849669713050422087146529276096275674405586372644921617579204590707442052034629399293707352087125913172936196578531403091494761365831519945150411 :=
  (((((((((((((((((b35.join b67 (by decide) (by decide)).join b99 (by decide) (by decide)).join b131 (by decide) (by decide)).join b163 (by decide) (by decide)).join b195 (by decide) (by decide)).join b227 (by decide) (by decide)).join b259 (by decide) (by decide)).join b291 (by decide) (by decide)).join b323 (by decide) (by decide)).join b355 (by decide) (by decide)).join b387 (by decide) (by decide)).join b419 (by decide) (by decide)).join b451 (by decide) (by decide)).join b483 (by decide) (by decide)).join b515 (by decide) (by decide)).join b547 (by decide) (by decide)).join b579 (by decide) (by decide)).join part631 (by decide) (by decide)

theorem test631 : lowerTest 631 114 169 6567 74 := by
  unfold lowerTest
  rw [below631.1,below631.2]
  exact ⟨by decide,by decide +kernel,by decide +kernel⟩

theorem part1019 : Block 995 1019 3 1019050649 := by
  unfold Block
  decide +kernel

theorem below1019 : Block 35 1019 159 99838309110959730777916308894623220253500964497029838211286469950099469819735248875361986349398633183839703694258179351930925372206298231499649573646369195088147468931446301526357437679768303216720255801079372050921644891013973592801113256916149425670846733085948052586677083397915678344518824831200867866537935166702406916133556309020162446938818199601729617006497894571652182940069828932359957544803699580319 :=
  (((((((((((((((((((((((((((((b35.join b67 (by decide) (by decide)).join b99 (by decide) (by decide)).join b131 (by decide) (by decide)).join b163 (by decide) (by decide)).join b195 (by decide) (by decide)).join b227 (by decide) (by decide)).join b259 (by decide) (by decide)).join b291 (by decide) (by decide)).join b323 (by decide) (by decide)).join b355 (by decide) (by decide)).join b387 (by decide) (by decide)).join b419 (by decide) (by decide)).join b451 (by decide) (by decide)).join b483 (by decide) (by decide)).join b515 (by decide) (by decide)).join b547 (by decide) (by decide)).join b579 (by decide) (by decide)).join b611 (by decide) (by decide)).join b643 (by decide) (by decide)).join b675 (by decide) (by decide)).join b707 (by decide) (by decide)).join b739 (by decide) (by decide)).join b771 (by decide) (by decide)).join b803 (by decide) (by decide)).join b835 (by decide) (by decide)).join b867 (by decide) (by decide)).join b899 (by decide) (by decide)).join b931 (by decide) (by decide)).join b963 (by decide) (by decide)).join part1019 (by decide) (by decide)

theorem test1019 : lowerTest 1019 170 215 10895 79 := by
  unfold lowerTest
  rw [below1019.1,below1019.2]
  exact ⟨by decide,by decide +kernel,by decide +kernel⟩

theorem limits :
    lowerTest 79 21 29 459 50 ∧
    lowerTest 127 30 46 935 55 ∧
    lowerTest 223 47 75 1937 62 ∧
    lowerTest 389 76 113 3840 68 ∧
    lowerTest 631 114 169 6567 74 ∧
    lowerTest 1019 170 215 10895 79 :=
  ⟨test79, test127, test223, test389, test631, test1019⟩

end RudinSmall.Plus.Support
end
