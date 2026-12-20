module

public import Pivot.SmallHeights
public import Pivot.SmallHeightRat
public import Pivot.SmallScale

@[expose] public section

/-!
The actual cutoff used in the finite table follows with no hypothesis on
the value of the constant in the approximate parallelogram identity.
-/
set_option autoImplicit false
noncomputable section
namespace RudinEC
open RudinDescent

variable {U V : ℤ} {P T : (E U V).Point}

lemma int_heightMax (h : 0 ≤ X P) : (heightMax P : ℤ) = max (X P) (Z P) := by
  rw [heightMax, Nat.cast_max,Int.natCast_natAbs,Int.natCast_natAbs,abs_of_nonneg h,
      abs_of_nonneg (Z_nonneg P)]

lemma error_from_zero (u : 0 < U) (v : U < V) (l : V < 4096) (h : 0 ≤ X P) :
    dupError ht P 200 := by
  have nn (i : ℕ) : 0 ≤ X (twice P i) := by
    induction i with
    | zero => exact h
    | succ i ih => exact (height_dup_bounds u v l ih).1
  intro i
  rw [twice]
  obtain ⟨p,lo,hi⟩ := height_dup_bounds u v l (nn i)
  rw [← int_heightMax p,← int_heightMax (nn i)] at lo hi
  exact ht_error_of_bounds (by exact_mod_cast lo) (by exact_mod_cast hi)

lemma height_reps {Q : (E U V).Point} (e : P.xRep = Q.xRep) :
    X P = X Q ∧ Z P = Z Q ∧ ht P = ht Q := by simp [X,Z,ht_eq,e]

theorem bounded_multiple [(E U V).IsElliptic] (u : 0 < U) (v : U < V) (l : V < 4096)
    (ht' : 0 ≤ X T) (hp' : 0 ≤ X P) (diff : P.xRep ≠ T.xRep)
    (reps : representatives ht T) (free : noOddTorsion (E U V).Point)
    (sat : saturated T) (dbl : ∃ Y, P-T = (2:ℤ) • Y)
    {L j : ℕ} (lo : 2^L ≤ heightMax (twice T j))
    (hi : heightMax P ≤ 2^12064) (pos : 200 < 3*L) :
    ∃ m : ℕ, 3 ≤ m ∧ Odd m ∧ m ≤ Nat.sqrt ((3*12064+200)*4^j/(3*L-200)) ∧
      P.xRep = (m • T).xRep := by
  obtain ⟨n,odd,eq⟩ := odd_multiple (ht_data U V) reps free sat dbl
  let m := n.natAbs
  have e : P.xRep = (m • T).xRep := by
    rcases Int.natAbs_eq n with b|b
    · rw [eq,b,natCast_zsmul]
    rw [eq,b,neg_smul,natCast_zsmul, WeierstrassCurve.Affine.Point.xRep_neg]
  have ne : m ≠ 1 := by
    intro same
    exact diff (by simpa only [same,one_smul] using e)
  have lower : 3 ≤ m := by
    obtain ⟨w,h⟩ := (show Odd m from odd.natAbs)
    omega
  obtain ⟨ex,ez,_⟩ := height_reps e
  have nonneg : 0 ≤ X (m • T) := ex ▸ hp'
  have high : heightMax (m • T) ≤ 2^12064 := by
    simpa only [heightMax,ex,ez] using hi
  exact ⟨m,lower,odd.natAbs,small_bound (ht_data U V)
    (error_from_zero u v l ht') (error_from_zero u v l nonneg)
    ((le_ht_iff _ _).mpr lo) (by simpa using (ht_le_iff _ _).mpr high) rfl pos,e⟩

end RudinEC
