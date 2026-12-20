/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.QuickMasks

@[expose] public section


namespace Rudin.Elliptic
variable {n : ℕ} {a q : ℤ} {v : ℕ → ℕ} {p : Pattern} {i M H lo : ℕ} {d e : ℤ}

theorem Occurs.trial_bound (o : Occurs n v p i e) (r : Rival n q a v)
    (hc : Capped n q a v) (hr : p.Ready M) (hh : v n ≤ H)
    (hd : e = d ∨ e = -d) (ht : p.trialRow d M H lo = true) : n+1 ≤ lo := by
  obtain ⟨k,hk,hk',heq⟩ := o.multiple_P r hr.group hr.small hr.odd hr.free
  obtain ⟨L,hL⟩ := hr.cover
  have hm := o.limited r hc hr.small heq hL
  have hg : Ladder.Shows (p.base,1) p.P :=
    ⟨p.outer_P,by rw [p.pack_P]; exact ⟨1,by simp [Pattern.z₀],by simp [Pattern.z₀]⟩⟩
  have ht' := (hg.ladder k).1.sign heq
  have h₀ : p.fifth d 0 k = true := by
    have hu := o.fifth_hit r heq o.start
    rw [sub_self] at hu
    rcases hd with hh|hh
    · rwa [←hh]
    · rwa [hh,←neg_zero (G:=ℤ),p.reverse_fifth] at hu
  change Pattern.possibleAt (p.ratioPair d k).1 (p.ratioPair d k).2 0 = true at h₀
  rw [Pattern.possibleAt,Bool.and_eq_true,decide_eq_true_eq] at h₀
  apply le_trans _ (p.trial_bound ht hk hk' hm h₀.1)
  apply le_trans _ (List.toFinset_card_le _)
  obtain ⟨l,hl,he⟩ := o.last
  have hv := (r.le o.start le_rfl).trans hh
  have hw := (r.le hl le_rfl).trans hh
  let f := fun j => if e=d then H+v i-v j else H+v j-v i
  rw [←Finset.card_range (n+1)]
  refine Finset.card_le_card_of_injOn f ?_ ?_
  · intro j hj
    have hj' := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have hu := (r.le hj' le_rfl).trans hh
    rw [Finset.mem_coe,List.mem_toFinset,Pattern.pool,List.mem_filter,List.mem_range]
    constructor
    · unfold f
      split
      next h => rw [h] at he; omega
      next h => rw [hd.resolve_left h,mul_neg] at he; omega
    · apply quickSquare_of_square
      have hs := o.filter_square r ht' hj'
      change IsSquare (p.filterValue d ((H:ℤ)-f j) (Ladder.pair p.E.B p.E.C (p.base,1) k).1)
      by_cases h : e=d
      · rw [←h,show (H:ℤ)-f j = (v j:ℤ)-v i by simp only [f,h,↓reduceIte]; omega]
        exact hs
      · rw [hd.resolve_left h] at hs
        rw [show (H:ℤ)-f j = -((v j:ℤ)-v i) by simp only [f,h,↓reduceIte]; omega]
        convert hs using 1
        unfold Pattern.filterValue
        ring
  · intro j hj k' hk' he'
    have h₁ := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have h₂ := Nat.le_of_lt_succ (Finset.mem_range.mp hk')
    have hjh := (r.le h₁ le_rfl).trans hh
    have hkh := (r.le h₂ le_rfl).trans hh
    unfold f at he'
    rcases lt_trichotomy j k' with h|h|h
    · have := r.rise j k' h h₂
      split at he' <;> omega
    · exact h
    · have := r.rise k' j h h₁
      split at he' <;> omega

namespace Row
variable {t : Row}

theorem certifyTrial (hr : p.Ready M) (hs : p.trialRow d M H lo = true)
    (hd : 0 < d) (he : (t.x:ℤ) = p.a*d ∧ (t.y:ℤ) = p.b*d ∧ (t.z:ℤ) = p.c*d) :
    Valid lo H t := by
  cases t
  dsimp only at he
  intro n q a v hn hh r hc i j k l hij hjk hkl hl
  have h₁ := r.rise i j hij (by omega)
  have h₂ := r.rise j k hjk (by omega)
  have h₃ := r.rise k l hkl hl
  have hx := mul_lt_mul_of_pos_right p.hab hd
  have hy := mul_lt_mul_of_pos_right p.hbc hd
  constructor
  · intro h
    simp only [row,Row.mk.injEq] at h
    have o : Occurs n v p i d :=
      ⟨by omega,hd.ne',⟨j,by omega,by omega⟩,⟨k,by omega,by omega⟩,⟨l,hl,by omega⟩⟩
    exact (Nat.not_succ_le_self n) ((o.trial_bound r hc hr hh (Or.inl rfl) hs).trans hn)
  · intro h
    simp only [row,rev,Row.mk.injEq] at h
    have o : Occurs n v p l (-d) :=
      ⟨hl,neg_ne_zero.mpr hd.ne',⟨k,by omega,by rw [mul_neg]; omega⟩,
      ⟨j,by omega,by rw [mul_neg]; omega⟩,⟨i,by omega,by rw [mul_neg]; omega⟩⟩
    exact (Nat.not_succ_le_self n) ((o.trial_bound r hc hr hh (Or.inr rfl) hs).trans hn)

end Row
end Rudin.Elliptic
