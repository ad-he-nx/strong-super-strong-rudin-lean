module

public import Pivot.SmallElevenSpan

@[expose] public section

/-!
The local eleven-hit constraints, their location in the original row,
and the two proper-block bounds involving marks outside the eleven.
-/
set_option autoImplicit false
noncomputable section
namespace RudinWindow
open RudinsConjecture

structure Tight11 (q b : ℕ) (s : Fin 11 → ℕ) : Prop where
  good : IsNontrivial q b
  mono : StrictMono s
  zero : s 0 = 0
  tight : ∀ i : Fin 11, 0 < i.val → 0 < s i ∧ s i ≤ 11*i.val-1
  hit : ∀ i, IsSquare (q*s i+b)
  spacing : ∀ i k : Fin 11, i ≤ k → s i + spanNeed (k.val-i.val+1) ≤ s k

namespace Tight11
variable {q b : ℕ} {s : Fin 11 → ℕ} (p : Tight11 q b s)
include p

theorem prefix_bound (i : Fin 11) : spanNeed (i.val+1) ≤ s i := by
  have h := p.spacing 0 i (show (0:Fin 11).val ≤ i.val from Nat.zero_le _)
  rw [p.zero, zero_add, show (0:Fin 11).val = 0 from rfl, Nat.sub_zero] at h
  exact h

theorem suffix (i : Fin 11) : s i + spanNeed (11-i.val) ≤ s 10 := by
  have val : (10:Fin 11).val = 10 := rfl
  have h := p.spacing i 10 (show i.val ≤ (10:Fin 11).val by omega)
  rw [show (10:Fin 11).val-i.val+1 = 11-i.val by omega] at h
  exact h

theorem span : 40 ≤ s 10 ∧ s 10 ≤ 109 := by
  exact ⟨p.prefix_bound 10, (p.tight 10 (by decide)).2⟩

theorem cap (i : Fin 11) : s i + spanNeed (11-i.val) ≤ 109 :=
  (p.suffix i).trans p.span.2

/-- The first positive index is at most 10. This bounds the translated
constant itself, irrespective of the original index of the block. -/
theorem joint : 4*b < (q*11)^2 := by
  have h := p.tight 1 (by decide)
  have v : (1:Fin 11).val = 1 := rfl
  have z := p.zero
  exact RudinCompanion.pair_limit p.good.1 (show s 0 < s 1 by omega)
    (show s 1 < 11 by omega) (p.hit 0) (p.hit 1)

theorem small_start (bits : q < 2^3200) : b < 2^6406 := by
  have total : q*11 ≤ 2^3200*2^4 := Nat.mul_le_mul bits.le (by decide)
  have eq : ((2:ℕ)^3200*2^4)^2 = 4*2^6406 := by
    rw [← pow_add, ← pow_mul, show (3200+4)*2=2+6406 by decide, pow_add,
      show (2:ℕ)^2=4 by decide]
  have small := p.joint.trans_le ((Nat.pow_le_pow_left total 2).trans_eq eq)
  exact lt_of_not_ge fun ge => small.not_ge (Nat.mul_le_mul_left _ ge)

end Tight11

structure Link11 {K N q a : ℕ} (r : Row K N q a) (j : Fin K)
    (ix : Fin 11 → Fin K) (b : ℕ) (s : Fin 11 → ℕ) : Prop where
  peak : Peak11 r j
  room : j.val+10 < K
  index : ∀ i, (ix i).val = j.val+i.val
  anchor_eq : b = q*r.n j+a
  offset : ∀ i, r.n j + s i = r.n (ix i)

namespace Link11
variable {K N q a b : ℕ} {r : Row K N q a} {j : Fin K}
  {ix : Fin 11 → Fin K} {s : Fin 11 → ℕ} (h : Link11 r j ix b s)
include h

theorem first : ix 0 = j := Fin.ext (by rw [h.index]; rfl)

theorem difference (i : Fin 11) : s i = r.n (ix i) - r.n j := by
  have := h.offset i
  omega

theorem value (i : Fin 11) : q*s i+b = q*r.n (ix i)+a := by
  rw [h.anchor_eq, ← add_assoc, ← mul_add, Nat.add_comm (s i), h.offset]

/-- Compare the entire prefix up to the mark if it is proper. -/
theorem initial (i : Fin 11) (short : j.val+i.val+1 < K) :
    spanNeed (j.val+i.val+1) ≤ r.n j + s i := by
  rw [h.offset, ← h.index]
  exact r.left11 (ix i) (by rw [h.index]; exact short)

/-- Compare the entire suffix beginning at the mark if it is proper.
At j=i=0 the full bad row cannot be used as a shorter interval. -/
theorem terminal (i : Fin 11) (pos : 0 < j.val+i.val) :
    r.n j + s i + spanNeed (K-(j.val+i.val)) < N := by
  rw [h.offset, ← h.index]
  exact r.right11 (ix i) (by rw [h.index]; exact pos)

theorem budget (i : Fin 11) (pos : 0 < j.val+i.val) :
    11*j.val + s i + spanNeed (K-(j.val+i.val)) < t K := by
  have low := h.peak.lower
  have endHit := h.terminal i pos
  have upper := RudinWindow.length r.strict
  omega

theorem end_budget : 11*j.val + s 10 + spanNeed (K-(j.val+10)) < t K := by
  have v : (10:Fin 11).val = 10 := rfl
  exact h.budget 10 (by omega)

end Link11

theorem Row.tight_eleven {K N q a : ℕ} (r : Row K N q a) (few : K ≤ 21) :
    ∃ (j : Fin K) (ix : Fin 11 → Fin K) (b : ℕ) (s : Fin 11 → ℕ),
      Link11 r j ix b s ∧ Tight11 q b s := by
  obtain ⟨j,peak⟩ := r.last_peak11
  have room := peak.room few
  let ix (i : Fin 11) : Fin K := ⟨j.val+i.val, by omega⟩
  let b := q*r.n j+a
  let s (i : Fin 11) := r.n (ix i) - r.n j
  have index (i : Fin 11) : (ix i).val = j.val+i.val := rfl
  have ge (i : Fin 11) : r.n j ≤ r.n (ix i) :=
    r.mono.monotone (show j.val ≤ (ix i).val by rw [index]; omega)
  have link : Link11 r j ix b s :=
    ⟨peak,room,index,rfl,fun i => Nat.add_sub_of_le (ge i)⟩
  refine ⟨j,ix,b,s,link,⟨r.shifted11 (r.n j),?_,?_,?_,?_,?_⟩⟩
  · intro i k lt
    have pair : ix i < ix k := show (ix i).val < (ix k).val by
      rw [index,index]
      exact Nat.add_lt_add_left (show i.val < k.val from lt) _
    have inc := r.mono pair
    have l := link.offset i
    have h := link.offset k
    omega
  · unfold s
    rw [link.first, Nat.sub_self]
  · intro i pos
    have lt : j < ix i := show j.val < (ix i).val by rw [index]; omega
    have inc := r.mono lt
    have w := peak.last (ix i) lt
    rw [index] at w
    have shift := link.offset i
    omega
  · intro i
    rw [link.value]
    exact r.hit (ix i)
  · intro i k le
    have many := r.many
    have order : i.val ≤ k.val := le
    have ik : ix i ≤ ix k := show (ix i).val ≤ (ix k).val by rw [index,index]; omega
    have eq : (ix k).val-(ix i).val+1 = k.val-i.val+1 := by rw [index,index]; omega
    have gap := r.block11 (ix i) (ix k) ik (by omega)
    rw [eq, ← link.offset i, ← link.offset k] at gap
    omega

end RudinWindow
