/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.RowBits

@[expose] public section


namespace Rudin.Elliptic.Row
open Band

/-- Lists in the search have the most recent hit first. -/
def pairs (bits z y : ℕ) : List ℕ → Bool
  | [] => true
  | b::s => (s.all fun a => good bits (b-a) (z-a) (y-a)) && pairs bits z y s

def triples (bits y : ℕ) : List ℕ → Bool
  | [] => true
  | z::s => pairs bits z y s && triples bits y s

def gaps (n y : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | d, a::s => decide (a + spacing n d ≤ y) && gaps n y (d+1) s

variable {n : ℕ} {a q : ℤ} {v : ℕ → ℕ} {ts : List Row}
    (h : Checked n (pos n) ts) (hp : pos n < 64)
    (r : Rival n q a v) (hc : Capped n q a v)

include h hp r hc in
theorem pairs_ok {j k l : ℕ} (hj : j < k) (hk : k < l) (hl : l ≤ n) :
    pairs (mask ts) (v k) (v l) (history v 0 j) = true := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [history,Nat.zero_add,r.start,Nat.sub_zero,pairs,Bool.and_eq_true]
    refine ⟨List.all_eq_true.mpr ?_,ih (by omega)⟩
    intro x hx
    obtain ⟨i,_,hi,rfl⟩ := mem_history hx
    rw [r.start,Nat.sub_zero]
    exact good_of_checked h hp r hc (by omega) hj hk hl

include h hp r hc in
theorem triples_ok {k l : ℕ} (hk : k < l) (hl : l ≤ n) :
    triples (mask ts) (v l) (history v 0 k) = true := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [history,Nat.zero_add,r.start,Nat.sub_zero,triples,Bool.and_eq_true]
    exact ⟨pairs_ok h hp r hc (by omega) hk hl,ih (by omega)⟩

include r hc in
theorem gaps_ok (hb : Before n) {k l d : ℕ} (hk : k+d = l) (hl : l ≤ n) :
    gaps n (v l) d (history v 0 k) = true := by
  have hh := r.distance hc hb k d (by omega)
  rw [hk] at hh
  induction k generalizing d with
  | zero =>
    rw [history,gaps,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨by rwa [←r.start],rfl⟩
  | succ k ih =>
    rw [history,Nat.zero_add,r.start,Nat.sub_zero,gaps,Bool.and_eq_true,decide_eq_true_eq]
    refine ⟨hh,ih (d:=d+1) (by omega) ?_⟩
    rw [←show k+(d+1) = l by omega]
    exact r.distance hc hb k _ (by omega)

end Rudin.Elliptic.Row
