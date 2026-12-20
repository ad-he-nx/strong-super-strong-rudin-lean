module

public import Pivot.WindowAverage
public import Pivot.WindowPrimeList

@[expose] public section

/-!
Determinant input restricted to the only case in which it is needed.
The first K−15 odd primes give an admissible choice of S in the paper
bound. Replacing them by any such set preserves the formal implication.
-/
set_option autoImplicit false
noncomputable section
namespace RudinWindow
open RudinsConjecture

def U (K : ℕ) (S : Finset ℕ) : ℝ :=
  2*(∑ p ∈ S, Real.log (p:ℝ)) - ((K:ℝ)/9)*Real.log (K:ℝ) - 10*Real.log (Y K)

def PS5 : Prop :=
  ∀ N q a K : ℕ, 6 ≤ N → 0 < q → 0 < a → q.Coprime a → q ≠ 24 → 8 ∣ q →
    K = Q N q a → 220 ≤ K → K ≤ 1999 → N ≤ t K →
    IsSquare a → IsSquare (q*(N-1)+a) →
    ∃ S : Finset ℕ, S.card+15=K ∧ (∀ p ∈ S, p.Prime ∧ 3 ≤ p) ∧
      ((K:ℝ)-1)/(K:ℝ) * U K S ≤ Real.log (q:ℝ)

theorem determinant_floor {K : ℕ} {S : Finset ℕ} (lo : 220 ≤ K) (hi : K ≤ 1999)
    (size : S.card+15=K) (ps : ∀ p ∈ S, p.Prime ∧ 3 ≤ p) :
    2195 + 2*((K:ℝ)-220) ≤ ((K:ℝ)-1)/(K:ℝ) * U K S := by
  have pos : 0 < K := by omega
  have large : (220:ℝ) ≤ K := by exact_mod_cast lo
  have small : (K:ℝ) ≤ 1999 := by exact_mod_cast hi
  have k0 : 0 < (K:ℝ) := by positivity
  have gap := sub_nonneg.mpr large
  have loss : (K:ℝ)*Real.log (K:ℝ) ≤ (K:ℝ)*5.412 + 1999*((K:ℝ)-220)/256 := by
    linarith only [mul_le_mul_of_nonneg_left (count_upper pos) k0.le,
      mul_le_mul_of_nonneg_right small gap]
  have bound : 2209 + 12*((K:ℝ)-220) ≤ U K S := by
    unfold U
    linarith only [loss,large,width_upper pos,price_floor lo size ps]
  have factor : (219:ℝ)/220 ≤ ((K:ℝ)-1)/(K:ℝ) := by
    rw [le_div_iff₀ k0]
    linarith only [large]
  have posU : 0 ≤ 2209 + 12*((K:ℝ)-220) := by linarith only [large]
  have posF : 0 ≤ ((K:ℝ)-1)/(K:ℝ) := (show (0:ℝ) ≤ 219/220 by norm_num).trans factor
  exact (show 2195 + 2*((K:ℝ)-220) ≤ 219/220*(2209 + 12*((K:ℝ)-220)) by
    linarith only [large]).trans (mul_le_mul factor bound posU posF)

theorem conflict {K q : ℕ} {S : Finset ℕ} (lo : 220 ≤ K) (hi : K ≤ 1999)
    (size : S.card+15=K) (ps : ∀ p ∈ S, p.Prime ∧ 3 ≤ p)
    (det : ((K:ℝ)-1)/(K:ℝ) * U K S ≤ Real.log (q:ℝ))
    (pivot : 0.011595*Real.log (q:ℝ) ≤ avg K) : False := by
  linarith only [after lo,pivot,det,determinant_floor lo hi size ps]

end RudinWindow
