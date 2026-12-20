/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.ResidueMask
public import Rudin.Candidates

@[expose] public section


namespace Rudin.Elliptic
open Finset

/-- Each entry m of the list denotes the modulus m+1. The filter
allows zero as a square. Both offsets and dilation are signed. -/
def Pattern.positions (p : Pattern) (d u : ℤ) (k T : ℕ) (mods : List ℕ) :=
  (range (2*T+1)).filter fun j : ℕ => (mods.all fun m => p.maskAt d u k m ((j:ℤ)-T)) = true

def Near (b : Band) (n : ℕ) (v : ℕ → ℕ) (i : ℕ) : Prop :=
  ∃ x y, x ≤ i ∧ i ≤ y ∧ y ≤ n ∧ v i ≤ v x+b.T ∧ v y ≤ v i+b.T ∧ x+b.J ≤ y+1

variable {n : ℕ} {a q : ℤ} {v : ℕ → ℕ} {p : Pattern} {i : ℕ} {d : ℤ} {b : Band}

theorem near_of_dense {l m : ℕ} (hm : m ≤ n) (hd : b.Dense v l m)
    (hi : l ≤ i) (hi' : i ≤ m) : Near b n v i := by
  obtain ⟨x,y,_,hx,hy,hy',h₁,h₂,h₃⟩ := hd i hi hi'
  exact ⟨x,y,hx,hy,hy'.trans hm,h₁,h₂,h₃⟩

theorem Occurs.block (o : Occurs n v p i d) (r : Rival n q a v) (hb : Near b n v i)
    {G : p.E.Pt} {u : ℤ} (hg : Ladder.Shows (u,1) G)
    {k : ℕ} (he : (o.frame r).Q = k • G ∨ (o.frame r).Q = -(k • G))
    (mods : List ℕ) : b.J ≤ (p.positions d u k b.T mods).card := by
  obtain ⟨x,y,hx,hy,hyn,h₁,h₂,h₃⟩ := hb
  let f := fun l => v l + b.T - v i
  have hh (l : ℕ) (hl : l ∈ Icc x y) :
      l ≤ n ∧ v i ≤ v l + b.T ∧ v l ≤ v i + b.T := by
    obtain ⟨hxl,hly⟩ := mem_Icc.mp hl
    have := r.le hxl (hly.trans hyn)
    have := r.le hly hyn
    omega
  have hm : (Icc x y).card ≤ (p.positions d u k b.T mods).card := by
    apply card_le_card_of_injOn f
    · intro l hl
      obtain ⟨hln,hc,hd⟩ := hh l hl
      apply mem_filter.mpr
      refine ⟨mem_range.mpr (by unfold f; omega),List.all_eq_true.mpr (fun m _ => ?_)⟩
      rw [show (f l:ℤ)-b.T = (v l:ℤ)-v i by unfold f; omega]
      exact o.mask r hg he m hln
    · intro l hl j hj hl'
      obtain ⟨hln,hc,_⟩ := hh l hl
      obtain ⟨hjn,hd,_⟩ := hh j hj
      unfold f at hl'
      rcases lt_trichotomy l j with h|h|h
      · have := r.rise l j h hjn; omega
      · exact h
      · have := r.rise j l h hln; omega
  rw [Nat.card_Icc] at hm
  omega

end Rudin.Elliptic
