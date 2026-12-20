/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.PairSpan

@[expose] public section


namespace Rudin.Opposite
open Finset
variable {n : ℕ} {a q : ℤ} {v x u : ℕ → ℕ} {δ Q A : ℕ}

/-- The square of every possible separation has the same remainder modulo
4Q. Its quotient and the side of the common center identify the hit. -/
theorem Scale.pair_count_le (s : Scale n q a v δ Q A x u) (r : Rival n q a v)
    (hq : 4*v n < Q) : (paired n δ Q x).card ≤ (v n^2/(4*Q)+1)*2 := by
  by_cases hn : (paired n δ Q x).Nonempty
  case neg => simp [not_nonempty_iff_eq_empty.mp hn]
  obtain ⟨i,hi⟩ := hn
  obtain ⟨hi,j,hj,hd⟩ := mem_paired.mp hi
  let S := u i+u j
  have hS : S ≤ 2*u n := by unfold S; have := s.le i hi; have := s.le j hj; omega
  have hs : Q ∣ A+S := s.div_sum hi hj hd
  let f (k : ℕ) := (sep S (u k)^2/(4*Q),decide (2*u k ≤ S))
  let t := range (v n^2/(4*Q)+1) ×ˢ (univ : Finset Bool)
  have he : (paired n δ Q x).card ≤ t.card := by
    apply card_le_card_of_injOn f
    · intro k hk
      have h := (s.sep_props r hq hS hs hk).1
      exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
        (Nat.div_le_div_right (Nat.pow_le_pow_left h 2))),mem_univ _⟩
    · intro k hk l hl hkl
      have hm := (s.sep_props r hq hS hs hk).2.trans (s.sep_props r hq hS hs hl).2.symm
      change sep S (u k)^2%(4*Q) = sep S (u l)^2%(4*Q) at hm
      simp only [f,Prod.mk.injEq,decide_eq_decide] at hkl
      have ha : sep S (u k)^2 = sep S (u l)^2 := by
        calc
          _ = _ := (Nat.mod_add_div _ (4*Q)).symm
          _ = _ := by rw [hm,hkl.1,Nat.mod_add_div]
      have hsep : sep S (u k) = sep S (u l) := by
        by_contra hn
        rcases lt_or_gt_of_ne hn with h|h <;> nlinarith
      have hu : u k = u l := by unfold sep at hsep; omega
      have hk' := (mem_paired.mp hk).1
      have hl' := (mem_paired.mp hl).1
      rcases lt_trichotomy k l with h|h|h
      · exact ((s.rise k l h hl').ne hu).elim
      · exact h
      · exact ((s.rise l k h hk').ne hu.symm).elim
  simpa [t] using he

theorem Scale.pair_inequality (s : Scale n q a v δ Q A x u) (r : Rival n q a v)
    (hq : 4*v n < Q) :
    2*n ≤ slots q.natAbs + 2*(v n^2/(4*Q)) := by
  have := s.pair_count_le r hq
  have := s.partner_count r (by omega)
  omega

end Rudin.Opposite
