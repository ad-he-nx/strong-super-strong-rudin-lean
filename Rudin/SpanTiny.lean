/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.SpanDescent

@[expose] public section


/-! At the first four relevant jumps an odd step would give too many
different square classes mod 16 or mod 32. -/
namespace Rudin.Span
open Finset
variable {q a n : ℕ} {v : ℕ → ℕ}

def squareClasses (d : ℕ) := (range d).image (fun x => x*x%d)

theorem odd_count (r : Rival n q a v) (odd : Odd q) {j : ℕ} (width : pos n < 2^j) :
    n+1 ≤ (squareClasses (2^j)).card := by
  let d := 2^j
  let f (i : ℕ) := (q * v i + a) % d
  have cop : d.Coprime q := (Nat.coprime_two_left.mpr odd).pow_left j
  have ins (i : ℕ) (hi : i ∈ range (n+1)) : i ≤ n :=
    Nat.le_of_lt_succ (mem_range.mp hi)
  have bd (i : ℕ) (hi : i ∈ range (n+1)) : v i < d :=
    ((r.le (ins i hi) le_rfl).trans r.short).trans_lt width
  have inj : Set.InjOn f (↑(range (n+1)) : Set ℕ) := by
    intro x hx y hy eq
    have e : v x % d = v y % d :=
      Nat.ModEq.cancel_left_of_coprime cop (Nat.ModEq.add_right_cancel' a eq)
    rw [Nat.mod_eq_of_lt (bd x hx),Nat.mod_eq_of_lt (bd y hy)] at e
    rcases lt_trichotomy x y with h|h|h
    · exact False.elim ((r.rise x y h (ins y hy)).ne e)
    · exact h
    · exact False.elim ((r.rise y x h (ins x hx)).ne e.symm)
  have sub : (range (n+1)).image f ⊆ squareClasses d := by
    intro t ht
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
    obtain ⟨x,hx⟩ := natural_hit r (ins i hi)
    have hd : 0 < d := by unfold d; positivity
    apply mem_image.mpr
    refine ⟨x%d, mem_range.mpr (Nat.mod_lt _ hd),?_⟩
    unfold f
    rw [hx]
    exact (Nat.mul_mod x x d).symm
  have h := card_le_card sub
  rw [card_image_of_injOn inj,card_range] at h
  exact h

theorem tiny_odd (r : Rival n q a v) (odd : Odd q) (hi : n < 8) : False := by
  have hn := r.many
  by_cases he : n ≤ 6
  · have h := odd_count r odd (j:=4) ((pos_strict.monotone he).trans_lt (by decide))
    rw [show (squareClasses (2^4)).card = 4 by decide +kernel] at h
    omega
  have h := odd_count r odd (j:=5)
    ((pos_strict.monotone (show n ≤ 7 by omega)).trans_lt (by decide))
  rw [show (squareClasses (2^5)).card = 7 by decide +kernel] at h
  omega
end Rudin.Span
