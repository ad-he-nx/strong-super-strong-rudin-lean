/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.SpanRegion

@[expose] public section


/-!
The mod 3 and mod 9 partition used in the strong-Rudin literature
(see Smith's Pivot modules for the first-failure argument). Here the
descent works at equality and keeps divisibility by the original step.
-/
namespace Rudin.Span
open RudinABC Finset
variable {n q a k : ℕ} {v : ℕ → ℕ}

theorem square_three {b : ℕ} (h : IsSquare b) : b%3=1 ∨ b%9=0 := by
  obtain ⟨x,rfl⟩ := h
  have H : ∀ i : Fin 3, i.val * i.val % 3 = 1 ∨ i.val = 0 := by decide
  have u := H ⟨x%3,by omega⟩
  change x%3*(x%3)%3=1 ∨ x%3=0 at u
  rcases u with h|h
  · exact Or.inl ((Nat.mul_mod x x 3).trans h)
  · have d : 3 ∣ x := Nat.dvd_of_mod_eq_zero h
    exact Or.inr (Nat.mod_eq_zero_of_dvd (Nat.mul_dvd_mul d d))

theorem split_three (r : Rival n q a v) (ne : ¬3 ∣ q)
    (hu : 4 ≤ k) (hv : 4 ≤ n-k)
    (wu : pos n < 3*pos k) (wv : pos n < 9*pos (n-k))
    (ih : ∀ i, i = k ∨ i = n-k → ∀ b, q ∣ b → Clear i b) : False := by
  let P (i : ℕ) := (q * v i + a) % 3 = 1
  let I := range (n+1)
  have cq : Nat.Coprime 3 q := Nat.prime_three.coprime_iff_not_dvd.mpr ne
  have up : (I.filter P).card ≤ k := by
    refine local_class_bound r (ih _ (Or.inl rfl)) hu (by decide : 0 < 3) wu _ ?_ ?_
    · intro i hi
      exact Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hi).1)
    · intro i hi j hj
      have ei : (q*v i+a)%3=1 := (mem_filter.mp hi).2
      have ej : (q*v j+a)%3=1 := (mem_filter.mp hj).2
      exact Nat.ModEq.cancel_left_of_coprime cq (Nat.ModEq.add_right_cancel' a (ei.trans ej.symm))
  have low : (I.filter (fun i => ¬ P i)).card ≤ n-k := by
    have ins (i : ℕ) (hi : i ∈ I.filter (fun i => ¬ P i)) : i ≤ n :=
      Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hi).1)
    have zero (i : ℕ) (hi : i ∈ I.filter (fun i => ¬ P i)) :
        (q*v i+a)%9=0 := (square_three (natural_hit r (ins i hi))).resolve_left
          (mem_filter.mp hi).2
    refine local_class_bound r (ih _ (Or.inr rfl)) hv (by decide : 0 < 9) wv _ ins ?_
    intro i hi j hj
    exact Nat.ModEq.cancel_left_of_coprime (show Nat.gcd 9 q = 1 from cq.pow_left 2)
      (Nat.ModEq.add_right_cancel' a ((zero i hi).trans (zero j hj).symm))
  have sum := card_filter_add_card_filter_not (s:=I) P
  rw [show I.card = n+1 from card_range _] at sum
  omega

set_option maxHeartbeats 1500000 in
theorem three_width : ∀ i : Fin 219, 12 ≤ i.val →
    pos i.val < 3*pos (5*i.val/8) ∧ pos i.val < 9*pos (i.val-5*i.val/8) := by
  decide +kernel

theorem canonical_step {Q A : ℤ} (r : Rival n Q A v) :
    ∃ (k s b : ℕ) (u : ℕ → ℕ), k ≤ n ∧ 12 ≤ k ∧ k < 219 ∧
      Q.natAbs ∣ s ∧ 24 ∣ s ∧ Rival k s b u := by
  induction n using Nat.strong_induction_on generalizing Q A v with
  | h n ih =>
    obtain ⟨i,s,b,w,li,lo,hi,dv,es,t⟩ := descend_step r
    by_cases three : 3 ∣ s
    · exact ⟨i,s,b,w,li,lo,hi,dv,by omega,t⟩
    by_contra fail
    have wid := three_width ⟨i,hi⟩ lo
    apply split_three t three (k:=5*i/8) (by omega) (by omega) wid.1 wid.2
    intro j hj m hd q a u he tt
    obtain ⟨k,s',b',w',lk,lo',hi',dv',es',rr⟩ := ih j (by omega) tt
    rw [he] at dv'
    exact fail ⟨k,s',b',w',by omega,lo',hi',dvd_trans dv (dvd_trans hd dv'),es',rr⟩

/-- Below the first unverified jump both residue classes can already
be compared with the checked small cases. -/
theorem first_odd {Q A : ℤ} (r : Rival n Q A v) (ho : Odd Q.natAbs) (hi : n ≤ 22) :
    False := by
  have hq : (Q.natAbs:ℤ) = Q := Int.natAbs_of_nonneg (by have := r.step; omega)
  have ha : (A.natAbs:ℤ) = A := Int.natAbs_of_nonneg (by have := r.positive; omega)
  have nr : Rival n Q.natAbs A.natAbs v := by rwa [hq,ha]
  by_cases small : n < 12
  · exact base n r.many small r
  have h : ∀ j, 4 ≤ j → j ≤ 11 → Excluded j := fun j h t => base j h (by omega)
  let P (i : ℕ) := (Q.natAbs * v i + A.natAbs) % 8 = 1
  let I := range (n+1)
  have cq := Nat.coprime_two_left.mpr ho
  have up : (I.filter P).card ≤ n/2 := by
    refine class_bound nr (h _ (by omega) (by omega)) (by omega)
      (by decide : 0 < 8) (odd_width (by omega)) _ ?_ ?_
    · intro i hi
      exact Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hi).1)
    · intro i hi j hj
      have ei : (Q.natAbs*v i+A.natAbs)%8=1 := (mem_filter.mp hi).2
      have ej : (Q.natAbs*v j+A.natAbs)%8=1 := (mem_filter.mp hj).2
      exact Nat.ModEq.cancel_left_of_coprime (show Nat.gcd 8 Q.natAbs = 1 from cq.pow_left 3)
        (Nat.ModEq.add_right_cancel' A.natAbs (ei.trans ej.symm))
  have low : (I.filter (fun i => ¬ P i)).card ≤ (n+1)/2 := by
    have ins (i : ℕ) (hi : i ∈ I.filter (fun i => ¬ P i)) : i ≤ n :=
      Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hi).1)
    have even (i : ℕ) (hi : i ∈ I.filter (fun i => ¬ P i)) :
        (Q.natAbs*v i+A.natAbs)%4=0 := (square_residue (natural_hit nr (ins i hi))).resolve_left
          (mem_filter.mp hi).2
    refine class_bound nr (h _ (by omega) (by omega)) (by omega)
      (by decide : 0 < 4) ((even_width n).resolve_right (by omega)) _ ins ?_
    intro i hi j hj
    exact Nat.ModEq.cancel_left_of_coprime (show Nat.gcd 4 Q.natAbs = 1 from cq.pow_left 2)
      (Nat.ModEq.add_right_cancel' A.natAbs ((even i hi).trans (even j hj).symm))
  have sum := card_filter_add_card_filter_not (s:=I) P
  rw [show I.card = n+1 from card_range _] at sum
  omega

end Rudin.Span
