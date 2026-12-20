module

public import Pivot.SmallScan

@[expose] public section

/-!
Clearing the lowest set bit loses at most one candidate. Thus the
cardinality check remains correct in a kernel reduction even if a mask
contains set bits which do not occur as hits.
-/
set_option autoImplicit false
namespace RudinSmall

def sparse : ℕ → ℕ → Bool
  | 0,_ => false
  | k+1,C => if C=0 then true else sparse k (C &&& (C-1))

variable {C i j k : ℕ} {Y : Finset ℕ}

lemma bit_stays (a : C.testBit i = true) (b : C.testBit j = true) (lt : i < j) :
    (C &&& (C-1)).testBit j = true := by
  have p : 0 < 2^j := pow_pos (by decide) _
  have m : C % (2^j) ≠ 0 := by
    have h : (C % 2^j).testBit i = true := by simp [Nat.testBit_mod_two_pow,a,lt]
    intro e
    simp [e] at h
  have q : (C-1) / 2^j = C / 2^j := by
    have e := Nat.mod_add_div C (2^j)
    have l := Nat.mod_lt C p
    calc
      _ = (C % (2^j) - 1 + 2^j * (C / 2^j)) / 2^j := by congr 1; omega
      _ = _ := by rw [Nat.add_mul_div_left _ _ p,Nat.div_eq_of_lt (by omega),zero_add]
  rw [Nat.testBit_and,b,Bool.true_and,Nat.testBit_eq_decide_div_mod_eq,q]
  rw [Nat.testBit_eq_decide_div_mod_eq] at b
  exact b

lemma sparse_false (c : Y.card = k)
    (h : ∀ y ∈ Y, y ≤ 50 ∧ C.testBit (50-y) = true) : sparse k C = false := by
  induction k generalizing Y C with
  | zero => rfl
  | succ k ih =>
    have hy : Y.Nonempty := Finset.card_pos.mp (by omega)
    let x := Y.max' hy
    have mem : x ∈ Y := Finset.max'_mem Y hy
    obtain ⟨cap,bit⟩ := h _ mem
    have nz : C ≠ 0 := by intro w; simp [w] at bit
    rw [sparse,if_neg nz]
    refine ih (Y:=Y.erase x) (by rw [Finset.card_erase_of_mem mem,c,Nat.add_sub_cancel]) ?_
    intro y a
    obtain ⟨ne,v⟩ := Finset.mem_erase.mp a
    have e : y ≤ x := Finset.le_max' _ _ v
    exact ⟨(h y v).1, bit_stays bit (h y v).2 (by omega)⟩

end RudinSmall
