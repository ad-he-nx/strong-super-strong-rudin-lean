module

public import Pivot.SmallRow

@[expose] public section

/-! With the dilation absorbed into the signed step of a Quad, the
absolute step is below 2^3207. These estimates specialize the small
height proof to this range. The quartet equations keep the signed step. -/
set_option autoImplicit false
noncomputable section
namespace RudinDescent

variable {G : Type*} [AddCommGroup G] {P T : G} {h : G → ℝ}

theorem wide_bound (data : HeightData h) {m j L : ℕ}
    (ht : dupError h T 200) (hp : dupError h P 200)
    (lo : (L:ℝ) ≤ h (twice T j)) (hi : h P ≤ 6464) (eq : P = m • T)
    (pos : 200 < 3*L) :
    m ≤ Nat.sqrt ((3*6464+200)*4^j / (3*L-200)) := by
  have h₁ := multiplier data ht hp lo hi eq
  have h₂ : m^2 * (3*L-200) ≤ (3*6464+200)*4^j := by
    have e : (200:ℕ) ≤ 3*L := pos.le
    have a : ((m^2 * (3*L-200) : ℕ) : ℝ) ≤ (((3*6464+200)*4^j : ℕ) : ℝ) := by
      rw [Nat.cast_mul,Nat.cast_sub e]
      push_cast
      linarith only [h₁]
    exact_mod_cast a
  rw [Nat.le_sqrt]
  apply (Nat.le_div_iff_mul_le (by omega : 0 < 3*L-200)).mpr
  simpa only [sq] using h₂

end RudinDescent

namespace RudinEC
open RudinDescent

variable {U V : ℤ} {P T : (E U V).Point}

theorem wide_multiple [(E U V).IsElliptic] (u : 0 < U) (v : U < V) (l : V < 4096)
    (ht' : 0 ≤ X T) (hp' : 0 ≤ X P) (diff : P.xRep ≠ T.xRep)
    (reps : representatives ht T) (free : noOddTorsion (E U V).Point)
    (sat : saturated T) (dbl : ∃ Y, P-T = (2:ℤ) • Y)
    {L j : ℕ} (lo : 2^L ≤ heightMax (twice T j))
    (hi : heightMax P ≤ 2^6464) (pos : 200 < 3*L) :
    ∃ m : ℕ, 3 ≤ m ∧ Odd m ∧ m ≤ Nat.sqrt ((3*6464+200)*4^j/(3*L-200)) ∧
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
  have high : heightMax (m • T) ≤ 2^6464 := by
    simpa only [heightMax,ex,ez] using hi
  exact ⟨m,lower,odd.natAbs,wide_bound (ht_data U V)
    (error_from_zero u v l ht') (error_from_zero u v l nonneg)
    ((le_ht_iff _ _).mpr lo) (by simpa using (ht_le_iff _ _).mpr high) rfl pos,e⟩


namespace Quad
variable (F : Quad)


lemma sum_wide (step : |F.q| < 2^3207) : F.r + F.w ≤ 50*2^3207 := by
  have h : (F.r+F.w)*(F.w-F.r) = F.h*F.d*F.q := by linear_combination F.rd
  have diff : F.w-F.r ≠ 0 := by
    intro bad
    rw [bad,mul_zero] at h
    exact mul_ne_zero (mul_ne_zero F.h0.ne' F.d0.ne') F.nz h.symm
  have a : 1 ≤ |F.w-F.r| := abs_pos.mpr diff
  have b : 0 < F.r+F.w := add_pos F.r0 F.w0
  have c := congrArg abs h
  rw [abs_mul,abs_of_pos b,abs_mul (F.h*F.d),
      abs_of_pos (mul_pos F.h0 F.d0)] at c
  calc
    _ ≤ (F.r+F.w)*|F.w-F.r| := le_mul_of_one_le_right b.le a
    _ = F.h*F.d*|F.q| := c
    _ ≤ _ := mul_le_mul F.width step.le (abs_nonneg _) (by decide)

lemma upperWide (step : |F.q| < 2^3207) : heightMax F.P ≤ 2^6464 := by
  have h := F.r0
  have z := F.w0
  have k : F.B ≤ 50*50 := mul_le_mul (F.bc.trans_le (F.cd.trans_le F.d50).le).le
    (F.cd.trans_le F.d50).le F.c0.le (by decide)
  have p := F.Bpos
  have s : F.r ≤ 50*2^3207 := (le_add_of_nonneg_right z.le).trans (F.sum_wide step)
  have t : F.w ≤ 50*2^3207 := (le_add_of_nonneg_left h.le).trans (F.sum_wide step)
  refine upper_from_rep (N:=2^6464) F.P_rep ?_ ?_
  · rw [abs_of_nonneg (by positivity : 0 ≤ F.B*F.w^2)]
    calc
      _ ≤ (50*50)*(50*2^3207)^2 := by gcongr
      _ ≤ ((2^6464 : ℕ) : ℤ) := by decide +kernel
  rw [abs_of_nonneg (sq_nonneg _)]
  calc
    _ ≤ (50*2^3207)^2 := by gcongr
    _ ≤ ((2^6464 : ℕ) : ℤ) := by decide +kernel


end Quad
end RudinEC
