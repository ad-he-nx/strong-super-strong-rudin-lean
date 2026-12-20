/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.LinearSieve
public import Rudin.StencilProof

@[expose] public section


/-!
Parallel quadratic residue tests on a signed window.
Inspired by Evan Sinclair Smith's Pivot.SmallWideCore. Instead of
checking every position, check a single period and a shift identity.
A proposed multiplier that fails verification leaves every bit set.
-/
namespace Rudin.Span.Wheel
open Elliptic

def full : ℕ := 2^3601-1

def valid (p c m : ℕ) :=
  decide (0 < p) && (List.range p).all (fun i => m.testBit ((c*i^2)%p)) &&
  ((m >>> p) % (2^3601) == m % (2^3601))

variable {p c m u i : ℕ} {L M : ℤ}

theorem bit (h : valid p c m = true) (hi : i < 3601+p) :
    m.testBit i = m.testBit (i%p) := by
  simp only [valid,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases sm : i < p
    · rw [Nat.mod_eq_of_lt sm]
    have shift := congrArg (fun t : ℕ => t.testBit (i-p)) h.2
    simp only [Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,
      decide_eq_true (by omega : i-p < 3601), Bool.true_and] at shift
    have e : i-p+p=i := by omega
    rw [Nat.add_comm p,e] at shift
    rw [shift,ih _ (by omega : i-p < i) (by omega)]
    exact congrArg (fun j => m.testBit j) ((Nat.add_mod_right (i-p) p).symm.trans
      (congrArg (fun j => j%p) e))

def rotate (L M : ℤ) (p c m u : ℕ) :=
  let d : ℤ := c*(u:ℤ)^2
  if (d*M)%p = 1%(p:ℤ) then m >>> remNat (d*L) p else full

theorem rotate_hit (h : valid p c m = true) (hi : i < 3601)
    (hx : IsSquare (L+M*i)) : (rotate L M p c m u).testBit i = true := by
  have hh := h
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at hh
  have hp := hh.1.1
  unfold rotate
  dsimp only
  split
  next ok =>
    let d : ℤ := c*(u:ℤ)^2
    have inv : d*M ≡ 1 [ZMOD (p:ℤ)] := ok
    let j := remNat (d*L) p
    have hj : j < p := by
      have := Int.emod_lt_of_pos (d*L) (show (0:ℤ)<p by omega)
      unfold j remNat
      omega
    obtain ⟨x,hx⟩ := hx
    let y := ((u:ℤ)*x).natAbs
    have he : j+i ≡ c*y^2 [MOD p] := by
      apply Int.natCast_modEq_iff.mp
      unfold y
      rw [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Int.natAbs_sq]
      calc
        (j:ℤ)+i ≡ d*L+d*M*i [ZMOD (p:ℤ)] := (remNat_eq (d*L) hp).add
          (by simpa only [one_mul] using inv.symm.mul_right (i:ℤ))
        _ = d*(L+M*i) := by ring
        _ = (c:ℤ)*((u:ℤ)*x)^2 := by rw [hx];unfold d;ring
    have hc := List.all_eq_true.mp hh.1.2 (y%p) (List.mem_range.mpr (Nat.mod_lt _ hp))
    have e : (j+i)%p = c*(y%p)^2%p :=
      he.trans (((Nat.mod_modEq y p).pow 2).mul_left c).symm
    rw [Nat.testBit_shiftRight]
    change m.testBit (j+i) = true
    rw [bit h (by omega),e]
    exact hc
  next => rw [full,Nat.testBit_two_pow_sub_one,decide_eq_true hi]

structure Disk where
  p : ℕ
  g : ℕ
  a : ℕ
  b : ℕ
  codes : ℕ
  ha : valid p 1 a = true
  hb : valid p g b = true

def paint (T : Disk) (L M : ℤ) :=
  let t := (T.codes >>> (8*remNat M T.p))%256
  if t%2=0 then rotate L M T.p 1 T.a (t/2) else rotate L M T.p T.g T.b (t/2)

def keep (L M : ℤ) : List Disk → ℕ
  | [] => full
  | t::ts => paint t L M &&& keep L M ts

theorem keep_hit (ts : List Disk) (hi : i < 3601) (hx : IsSquare (L+M*i)) :
    (keep L M ts).testBit i = true := by
  induction ts with
  | nil => rw [keep,full,Nat.testBit_two_pow_sub_one,decide_eq_true hi]
  | cons t ts ih =>
    rw [keep,Nat.testBit_and,ih,Bool.and_true]
    unfold paint
    dsimp only
    split
    · exact rotate_hit t.ha hi hx
    · exact rotate_hit t.hb hi hx

end Rudin.Span.Wheel
