module

public import Pivot.SmallWideMasks

@[expose] public section

set_option autoImplicit false
namespace RudinSmall.Dual

def jump (C i n : ℕ) : ℕ := if C < 2^(i+n) then i else i+n

def top (C : ℕ) : ℕ :=
  let i := jump C 0 64
  let i := jump C i 32
  let i := jump C i 16
  let i := jump C i 8
  let i := jump C i 4
  let i := jump C i 2
  jump C i 1

variable {P : ℕ → Prop} {G C h y k : ℕ} {S : List ℕ} {Y : Finset ℕ}

lemma bit_order (hi : C < 2^(h+1)) (bit : C.testBit (109-y) = true)
    (hy : y ≠ 109-h) (ymax : y ≤ 109) : 109-y < h ∧ 109-h < y := by
  have cap : 109-y < h+1 := by
    apply Nat.lt_of_not_ge
    intro bad
    exact (Nat.ge_two_pow_of_testBit bit).not_gt
      (hi.trans_le (Nat.pow_le_pow_right (by decide) bad))
  omega

lemma stay {y : ℕ} (hi : C < 2^(h+1)) (bit : C.testBit (109-y) = true)
    (hy : y ≠ 109-h) (ymax : y≤109) :
    109-h < y ∧ (C % (2^h)).testBit (109-y) = true := by
  have u := bit_order hi bit hy ymax
  rw [Nat.testBit_mod_two_pow,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨by omega,by omega,bit⟩


lemma lowest {C y : ℕ} (hi : C < 2^(top C+1)) (bit : C.testBit (109-y) = true) :
    109-top C ≤ y := by
  have a := (Nat.ge_two_pow_of_testBit bit).trans_lt hi
  have b : 109-y < top C+1 := lt_of_not_ge fun q =>
    (Nat.pow_le_pow_right (by decide : 0 < 2) q).not_gt a
  omega

end RudinSmall.Dual
