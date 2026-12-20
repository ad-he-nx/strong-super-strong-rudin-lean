/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Eight

@[expose] public section


/-! A single short quartet can be tested once for every possible
extra hit in a bounded window. The window can straddle the anchor.
Both orientations use the same test. -/
namespace Rudin.Elliptic

namespace Pattern
variable (p : Pattern)

def supported (d : ℤ) (M H t : ℕ) :=
  let j := (H:ℤ)-t
  decide (j = 0 ∨ j = p.a*d ∨ j = p.b*d ∨ j = p.c*d) || !(p.kills d j M)

def support (d : ℤ) (M H : ℕ) :=
  ((List.range (2*H+1-(p.c*d).toNat)).filter (p.supported d M H)).length

theorem support_card (d : ℤ) (M H : ℕ) :
    p.support d M H =
      ((Finset.range (2*H+1-(p.c*d).toNat)).filter fun t => p.supported d M H t = true).card := by
  rw [support,←List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  congr 1
  ext i
  simp

end Pattern
variable {n : ℕ} {a q : ℤ} {v : ℕ → ℕ} {p : Pattern} {i M H : ℕ} {d e : ℤ}

theorem Occurs.support_bound (o : Occurs n v p i e) (r : Rival n q a v)
    (hc : Capped n q a v) (hr : p.Ready M) (hh : v n ≤ H)
    (hd : e = d ∨ e = -d) : n+1 ≤ p.support d M H := by
  obtain ⟨l,hl,he⟩ := o.last
  have hv := (r.le o.start le_rfl).trans hh
  have hw := (r.le hl le_rfl).trans hh
  let f := fun j => if e=d then H+v i-v j else H+v j-v i
  rw [p.support_card,←Finset.card_range (n+1)]
  apply Finset.card_le_card_of_injOn f
  · intro j hj
    have hj' := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have hu := (r.le hj' le_rfl).trans hh
    apply Finset.mem_filter.mpr
    constructor
    · rw [Finset.mem_range]
      unfold f
      split
      next h => rw [h] at he; omega
      next h => rw [hd.resolve_left h,mul_neg] at he; omega
    · simp only [Pattern.supported,Bool.or_eq_true]
      right
      apply Bool.eq_true_of_not_eq_false
      intro hk
      have hk' : p.kills d ((H:ℤ)-f j) M = true := by simpa using hk
      by_cases h : e=d
      · rw [←h] at hk'
        exact o.ban_fifth r hc hr hk' ⟨j,hj',by simp only [f,h,↓reduceIte]; omega⟩
      · have hk'' := p.reverse_kills hk'
        rw [←hd.resolve_left h] at hk''
        exact o.ban_fifth r hc hr hk'' ⟨j,hj',by simp only [f,h,↓reduceIte]; omega⟩
  · intro j hj k hk heq
    have hj' := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have hk' := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    have hjh := (r.le hj' le_rfl).trans hh
    have hkh := (r.le hk' le_rfl).trans hh
    unfold f at heq
    rcases lt_trichotomy j k with h|h|h
    · have := r.rise j k h hk'
      split at heq <;> omega
    · exact h
    · have := r.rise k j h hj'
      split at heq <;> omega

end Rudin.Elliptic
