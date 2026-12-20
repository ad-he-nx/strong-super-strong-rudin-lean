/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.AddHit

@[expose] public section


namespace Rudin.Elliptic.Row
open Band

def seek (n bits : ℕ) : ℕ → List ℕ → Bool
  | 0, _ => false
  | f+1, s =>
    let lo := s.headD 0 + 1
    let width := pos n + 1 - spacing n f - lo
    (List.range' lo width).all fun y =>
      if gaps n y 1 s && triples bits y s then seek n bits f (y::s) else true

def check (n : ℕ) (rows : List Row) := seek n (mask rows) n [0]

variable {n : ℕ} {a q : ℤ} {v : ℕ → ℕ} {ts : List Row}

theorem seek_false (h : Checked n (pos n) ts) (hp : pos n < 64)
    (r : Rival n q a v) (hc : Capped n q a v) (hb : Before n)
    (f k : ℕ) (hf : k+f = n) :
    seek n (mask ts) f (history v 0 k) = false := by
  induction f generalizing k with
  | zero => rfl
  | succ f ih =>
    apply Bool.eq_false_iff.mpr
    intro ht
    have hu := r.distance hc hb (k+1) f (by omega)
    rw [show k+1+f = n by omega] at hu
    have hl := r.rise k (k+1) (by omega) (by omega)
    have hv := r.short
    rw [seek,history_head,r.start,Nat.zero_add,Nat.sub_zero] at ht
    have hz := List.all_eq_true.mp ht (v (k+1)) (List.mem_range'_1.mpr ⟨hl,by omega⟩)
    have he := gaps_ok r hc hb (k:=k) (d:=1) rfl (by omega)
    have hd := triples_ok h hp r hc (by omega : k < k+1) (by omega)
    have hx := ih (k+1) (by omega)
    rw [history,Nat.zero_add,r.start,Nat.sub_zero] at hx
    simp [he,hd,hx] at hz

theorem exclude (hb : Before n) (h : Checked n (pos n) ts) (hp : pos n < 64)
    (he : check n ts = true) : ShortExclusion n := by
  intro q a v r hc
  exact Bool.false_ne_true ((seek_false h hp r hc hb n 0 (Nat.zero_add n)).symm.trans he)

end Rudin.Elliptic.Row
