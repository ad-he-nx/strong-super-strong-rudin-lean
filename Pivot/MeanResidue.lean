module

public import Pivot.MeanGap
public import Pivot.MeanTwo

@[expose] public section

/-! Dyadic accounting by the four residues of the signed differences
from the pivot. Both valuation orders in the cost are lower bounds. -/
set_option autoImplicit false
noncomputable section
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Beal.Cyclic.Fiber
open Real RudinPivot
open scoped Classical
namespace RudinMean

def residue (n : ℤ) : Fin 4 := ⟨(n % 4).toNat, by omega⟩
def price (i j : Fin 4) : ℕ :=
  if i = j then 2 else if i.val % 2 = j.val % 2 then 1 else 0

lemma price_le (x y : ℤ) (h : y-x ≠ 0) :
    (price (residue x) (residue y) : ℝ) ≤ ordZ 2 (y-x) := by
  have a : 2^price (residue x) (residue y) ∣ (y-x).natAbs := by
    have u : (2:ℤ)^price (residue x) (residue y) ∣ y-x := by
      unfold price
      split
      · rename_i e
        have r : (x % 4).toNat = (y % 4).toNat := congrArg Fin.val e
        norm_num
        omega
      split
      · rename_i _ e
        change (x % 4).toNat % 2 = (y % 4).toNat % 2 at e
        norm_num
        omega
      simp
    simpa only [Int.natAbs_pow,show (2:ℤ).natAbs = 2 by decide] using
      Int.natAbs_dvd_natAbs.mpr u
  unfold ordZ ordN
  exact_mod_cast (Nat.prime_two.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr h)).mp a

lemma price_to (z : ℤ) (hz : z ≠ 0) :
    (price 0 (residue z) : ℝ) ≤ ordZ 2 z := by
  simpa only [sub_zero,show residue 0 = 0 by decide] using price_le 0 z (by simpa using hz)

set_option maxHeartbeats 1000000 in
lemma residues : ∀ a b c d : Fin 4,
    5534785 ≤ 1534785 * (price 0 a + price 0 b + price 0 c + price 0 d) +
      1000000 * (price a b + price c d + (price a c + price b d) +
        (price a d + price b c)) := by decide

variable {q L : ℕ} {D : Data q L} {p : Nat.Primes} {d : Idx → Ext p}

lemma dyadic_cost (D : Data q L) (hp : p.val = 2) :
    α + 4/3 ≤ α*D.R p + D.G p/3 := by
  let f (i : Idx) := residue (D.D i)
  have r (i : Idx) : (price 0 (f i) : ℝ) ≤ D.r p i := by
    rw [Data.r,hp]; exact price_to _ (D.nz i)
  have h (i j : Idx) (ij : i ≠ j) : (price (f i) (f j) : ℝ) ≤ D.gap p i j := by
    rw [Data.gap,hp]; exact price_le _ _ (D.sep_ne ij)
  have v : (5534785:ℝ) ≤
      1534785 * ((price 0 (f 0):ℝ) + price 0 (f 1) + price 0 (f 2) + price 0 (f 3)) +
      1000000 * ((price (f 0) (f 1):ℝ) + price (f 2) (f 3) +
        ((price (f 0) (f 2):ℝ) + price (f 1) (f 3)) +
        ((price (f 0) (f 3):ℝ) + price (f 1) (f 2))) := by
    exact_mod_cast residues (f 0) (f 1) (f 2) (f 3)
  unfold α Data.R Data.G fourSum sixSum
  linarith only [v,r 0,r 1,r 2,r 3,h 0 1 (by decide),h 2 3 (by decide),
    h 0 2 (by decide),h 1 3 (by decide),h 0 3 (by decide),h 1 2 (by decide)]

lemma at_two (hd : D.Roots d) (hp : p.val = 2) (odd : Odd D.b) : Covers D d := by
  have eb : D.e p = 0 := by
    have n : ¬ 2 ∣ D.b := by obtain ⟨n,hn⟩ := odd; omega
    simp [Data.e,ordN,hp,Nat.factorization_eq_zero_of_not_dvd n]
  have cost := dyadic_cost D hp
  have cap : g D p ≤ -3 := by
    rw [g,ite_eq_left hp,penalty,eb]
    linarith only [cost]
  apply Covers.flat _ (by linarith only [cap])
  intro s
  apply (sharp_two (hd.flipped s) hp).mono
  rcases le_total (D.w (flip d s)) 8 with le|le
  · rw [max_eq_left (by linarith : D.w (flip d s) - 8 ≤ 0)]
    linarith only [cap]
  rw [max_eq_right (by linarith : 0 ≤ D.w (flip d s) - 8),g,ite_eq_left hp,penalty,eb,α]
  linarith only [width_le_G (hd.flipped s) eb,D.Rnn p,le]

end RudinMean
