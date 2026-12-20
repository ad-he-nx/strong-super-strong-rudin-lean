module

public import Pivot.SmallQuartet
public import Pivot.SmallMultiplier

@[expose] public section

/-! Integer coefficients are enough for a uniform endpoint bound. -/
set_option autoImplicit false
noncomputable section
namespace RudinEC

lemma max_scale {U V c d : ℤ} {P : (E U V).Point} (r : Rep P c d) :
    ∃ g : ℕ, 1 ≤ g ∧ max c.natAbs d.natAbs = g * heightMax P ∧
      (g:ℤ) ∣ c ∧ (g:ℤ) ∣ d := by
  obtain ⟨g,ne,e,f⟩ := rep_scale r
  refine ⟨g.natAbs,Int.natAbs_pos.mpr ne,?_,?_,?_⟩
  · rw [e,f,Int.natAbs_mul,Int.natAbs_mul,heightMax,mul_max_of_nonneg _ _ (Nat.zero_le _)]
  · rw [Int.natCast_natAbs,abs_dvd,e]
    exact dvd_mul_right ..
  rw [Int.natCast_natAbs,abs_dvd,f]
  exact dvd_mul_right ..

lemma upper_from_rep {U V c d : ℤ} {P : (E U V).Point} (r : Rep P c d) {N : ℕ}
    (hc : |c| ≤ (N:ℤ)) (hd : |d| ≤ (N:ℤ)) : heightMax P ≤ N := by
  obtain ⟨g,hg,e,_,_⟩ := max_scale r
  have a : c.natAbs ≤ N := by
    apply Int.ofNat_le.mp
    rwa [Int.natCast_natAbs]
  have b : d.natAbs ≤ N := by
    apply Int.ofNat_le.mp
    rwa [Int.natCast_natAbs]
  calc
    _ ≤ g*heightMax P := le_mul_of_one_le_left (Nat.zero_le _) hg
    _ ≤ N := e ▸ max_le a b

lemma lower_from_rep {U V c d : ℤ} {P : (E U V).Point} (r : Rep P c d) {N : ℕ}
    (h : N * Int.gcd c d ≤ max c.natAbs d.natAbs) : N ≤ heightMax P := by
  obtain ⟨g,hg,e,a,b⟩ := max_scale r
  have gd : g ∣ Int.gcd c d := by exact_mod_cast Int.dvd_coe_gcd a b
  have nz : 0 < Int.gcd c d := by
    rcases rep_nonzero r with ne|ne
    · exact Nat.pos_of_ne_zero fun h => ne (by simpa [h] using Int.gcd_dvd_left c d)
    exact Nat.pos_of_ne_zero fun h => ne (by simpa [h] using Int.gcd_dvd_right c d)
  apply le_of_mul_le_mul_left _ (show 0 < g from hg)
  rw [← e,mul_comm g]
  exact (Nat.mul_le_mul_left _ (Nat.le_of_dvd nz gd)).trans h

def exactDouble (U V : ℤ) (a b : ℤ) : ℕ → ℤ × ℤ
  | 0 => (a,b)
  | k+1 =>
    let i := exactDouble U V a b k
    (xNum U V i.1 i.2 i.1 i.2, denom U V i.1 i.2)

lemma exact_rep {U V a b : ℤ} {T : (E U V).Point} (r : Rep T a b) (k : ℕ) :
    Rep (RudinDescent.twice T k) (exactDouble U V a b k).1 (exactDouble U V a b k).2 := by
  induction k with
  | zero => exact r
  | succ k ih => exact duplicate ih

namespace Quad
variable (F : Quad)

lemma sum_bound : F.r + F.w ≤ 50*2^6000 := by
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
    _ ≤ _ := mul_le_mul F.width F.step.le (abs_nonneg _) (by decide)

lemma upperHeight : heightMax F.P ≤ 2^12064 := by
  have h := F.r0
  have z := F.w0
  have k : F.B ≤ 50*50 := mul_le_mul (F.bc.trans_le (F.cd.trans_le F.d50).le).le
    (F.cd.trans_le F.d50).le F.c0.le (by decide)
  have p := F.Bpos
  have s : F.r ≤ 50*2^6000 := (le_add_of_nonneg_right z.le).trans F.sum_bound
  have t : F.w ≤ 50*2^6000 := (le_add_of_nonneg_left h.le).trans F.sum_bound
  refine upper_from_rep (N:=2^12064) F.P_rep ?_ ?_
  · rw [abs_of_nonneg (by positivity : 0 ≤ F.B*F.w^2)]
    calc
      _ ≤ (50*50)*(50*2^6000)^2 := by gcongr
      _ ≤ ((2^12064 : ℕ) : ℤ) := by decide +kernel
  rw [abs_of_nonneg (sq_nonneg _)]
  calc
    _ ≤ (50*2^6000)^2 := by gcongr
    _ ≤ ((2^12064 : ℕ) : ℤ) := by decide +kernel

lemma lowerHeight (L j : ℕ)
    (test : let m := exactDouble F.u F.v F.B 1 j
            2^L * Int.gcd m.1 m.2 ≤ max m.1.natAbs m.2.natAbs) :
    2^L ≤ heightMax (RudinDescent.twice F.T j) := by
  have t : Rep F.T F.B 1 := ⟨1,one_ne_zero,by rw [Tx]; simp,by rw [Tx]; simp⟩
  exact lower_from_rep (exact_rep t j) test

end Quad
end RudinEC
