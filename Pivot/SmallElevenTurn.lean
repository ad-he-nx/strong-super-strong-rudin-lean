module

public import Pivot.SmallElevenPrefix

@[expose] public section

/-!
The two-sided refinement. Last maximum and first minimum of
the slope-eleven excess straddle the absolute index ten. Choose the
orientation in which the prefix ending there saves at least 33.
-/
set_option autoImplicit false
noncomputable section
namespace RudinWindow
open RudinsConjecture

structure Trough11 {K N q a : ℕ} (r : Row K N q a) (j : Fin K) : Prop where
  least : ∀ i, (r.n j:ℤ) - 11*j.val ≤ (r.n i:ℤ) - 11*i.val
  first : ∀ i, i < j → (r.n j:ℤ) - 11*j.val < (r.n i:ℤ) - 11*i.val

theorem Row.first_trough11 {K N q a : ℕ} (r : Row K N q a) : ∃ j, Trough11 r j := by
  let w (i : Fin K) := (r.n i:ℤ) - 11*i.val
  obtain ⟨y,_,bot⟩ := Finset.exists_min_image Finset.univ w ⟨r.lo, Finset.mem_univ _⟩
  let Y := Finset.univ.filter (fun i => w i = w y)
  have nonempty : Y.Nonempty := ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  let j := Y.min' nonempty
  have mem : j ∈ Y := Y.min'_mem nonempty
  have eq := (Finset.mem_filter.mp mem).2
  have low (i : Fin K) : w j ≤ w i := eq.trans_le (bot i (Finset.mem_univ _))
  refine ⟨j, low, ?_⟩
  intro i lt
  refine lt_of_le_of_ne (low i) ?_
  intro tie
  have same : w i = w y := tie.symm.trans eq
  have mi : i ∈ Y := Finset.mem_filter.mpr ⟨Finset.mem_univ _, same⟩
  exact (not_le_of_gt lt) (Y.min'_le i mi)

namespace Trough11
variable {K N q a : ℕ} {r : Row K N q a} {j : Fin K} (p : Trough11 r j)
include p

theorem deficit (few : K ≤ 21) : r.n j + 65 ≤ 11*j.val := by
  have last := p.least r.hi
  have val : r.hi.val = K-1 := rfl
  have endHit := r.bound r.hi
  have cap := early_room11 r.many few
  have upper := RudinWindow.length r.strict
  have many := r.many
  omega

theorem room (few : K ≤ 21) : 10 ≤ j.val := by
  by_contra! fail
  have many := r.many
  have tail := tail_room11 (show j.val+1 ≤ 10 by omega)
  have left := r.left11 j (by omega)
  have low := p.deficit few
  omega

end Trough11

theorem straddle11 {K N q a : ℕ} {r : Row K N q a} {i j : Fin K}
    (top : Peak11 r i) (bot : Trough11 r j) (few : K ≤ 21) :
    i.val ≤ 10 ∧ 10 ≤ j.val ∧ r.n j + 65 + 11*i.val ≤ r.n i + 11*j.val := by
  have left := top.room few
  have right := bot.room few
  have x := top.lower
  have y := bot.deficit few
  omega

/-- The same rule applies to indices and offsets. When rev is true,
the original position is obtained by subtracting d from the anchor. -/
def fit11 (rev : Bool) (anchor d original : ℕ) : Prop :=
  if rev then original+d = anchor else anchor+d = original

structure TurnLink {K N q a : ℕ} (r : Row K N q a) (rev : Bool) (j : Fin K)
    (ix : Fin 11 → Fin K) (b : ℕ) (s : Fin 11 → ℕ) : Prop where
  peak : if rev then Trough11 r j else Peak11 r j
  index : ∀ i : Fin 11, fit11 rev j.val i.val (ix i).val
  anchor_eq : b = q*r.n j+a
  offset : ∀ i, fit11 rev (r.n j) (s i) (r.n (ix i))
  middle : ∃ l : Fin 11, (ix l).val = 10 ∧ 0 < l.val ∧ s l+33 ≤ 11*l.val

theorem Row.choose_turn11 {K N q a : ℕ} (r : Row K N q a) (few : K ≤ 21) :
    ∃ (rev : Bool) (j : Fin K) (ix : Fin 11 → Fin K) (b : ℕ) (s : Fin 11 → ℕ),
      TurnLink r rev j ix b s := by
  obtain ⟨u,front,b0,s0,h,_⟩ := r.tight_eleven few
  obtain ⟨v,bot⟩ := r.first_trough11
  obtain ⟨left,right,_⟩ := straddle11 h.peak bot few
  let m : Fin K := ⟨10, by have := r.many; omega⟩
  have mv : m.val = 10 := rfl
  by_cases side : r.n m ≤ 77
  · let l : Fin 11 := ⟨10-u.val, by omega⟩
    have lv : l.val = 10-u.val := rfl
    have atMid : (front l).val = 10 := by rw [h.index]; omega
    have eq : front l = m := Fin.ext (atMid.trans mv.symm)
    have shift := h.offset l
    rw [eq] at shift
    have base := h.peak.lower
    exact ⟨false,u,front,b0,s0,⟨h.peak,fun i => (h.index i).symm,h.anchor_eq,h.offset,
      ⟨l,atMid,by omega,by omega⟩⟩⟩
  · let back (i : Fin 11) : Fin K := ⟨v.val-i.val, by omega⟩
    let s (i : Fin 11) := r.n v - r.n (back i)
    have index (i : Fin 11) : (back i).val+i.val = v.val := by
      change v.val-i.val+i.val = v.val
      omega
    have ge (i : Fin 11) : r.n (back i) ≤ r.n v :=
      r.mono.monotone (show (back i).val ≤ v.val by have := index i; omega)
    have off (i : Fin 11) : r.n (back i)+s i = r.n v := Nat.add_sub_of_le (ge i)
    let l : Fin 11 := ⟨v.val-10, by omega⟩
    have lv : l.val = v.val-10 := rfl
    have atMid : (back l).val = 10 := by have := index l; omega
    have eq : back l = m := Fin.ext (atMid.trans mv.symm)
    have shift := off l
    rw [eq] at shift
    have deficit := bot.deficit few
    exact ⟨true,v,back,q*r.n v+a,s,⟨bot,index,rfl,off,
      ⟨l,atMid,by omega,by omega⟩⟩⟩

end RudinWindow
