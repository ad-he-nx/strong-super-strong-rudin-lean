/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Ladder

@[expose] public section


namespace Rudin.Elliptic.Ladder
open Split

variable {E : Split} {P Q G : E.Pt} {x y g : ℤ × ℤ}

def Shows (x : ℤ × ℤ) (P : E.Pt) : Prop := ∃ h : E.Outer P, Tracks x (E.pack h)

theorem Shows.twice_ok (h : Shows x P) : Shows (twice E.B E.C x) (P+P) := by
  obtain ⟨hp,hx⟩ := h
  exact ⟨E.outer_double hp,by rw [E.pack_double hp]; exact hx.twice_ok⟩

theorem Shows.plus_ok (hx : Shows x P) (hy : Shows y Q) (hd : Shows g (Q-P)) :
    Shows (plus E.B E.C x y g) (P+Q) := by
  obtain ⟨hp,hx⟩ := hx
  obtain ⟨hq,hy⟩ := hy
  obtain ⟨hs,hd⟩ := hd
  have ht := E.outer_sub hp hq
  have hh : Tracks g (E.pack ht) := by
    have hu := E.pack_neg _ ht
    simp only [neg_sub] at hu
    rwa [←hu]
  exact ⟨_,hx.plus_ok hy hh (E.full_relation hp hq (E.outer_add hp hq) ht)⟩

theorem Shows.ladder (hg : Shows g G) (k : ℕ) :
    Shows (pair E.B E.C g k).1 (k • G) ∧ Shows (pair E.B E.C g k).2 ((k+1) • G) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rw [pair]
    by_cases hz : k = 0
    · subst k
      simp only [↓reduceIte,zero_add,one_smul]
      exact ⟨⟨E.outer_zero,1,by simp [E.pack_zero],by simp [E.zero_den]⟩,hg⟩
    obtain ⟨h₁,h₂⟩ := ih (k/2) (by omega)
    have h₃ := h₁.plus_ok h₂ (g:=g) (by rw [succ_nsmul,add_sub_cancel_left]; exact hg)
    have h₄ := h₁.twice_ok
    have h₅ := h₂.twice_ok
    rw [←add_nsmul] at h₃ h₄ h₅
    simp only [hz,↓reduceIte]
    split
    · rw [show k/2+k/2=k by omega] at h₄
      rw [show k/2+(k/2+1)=k+1 by omega] at h₃
      exact ⟨h₄,h₃⟩
    · rw [show k/2+(k/2+1)=k by omega] at h₃
      rw [show k/2+1+(k/2+1)=k+1 by omega] at h₅
      exact ⟨h₃,h₅⟩

theorem Shows.sign (h : Shows x P) (he : Q=P ∨ Q= -P) : Shows x Q := by
  rcases he with he|he
  · rwa [he]
  · obtain ⟨hp,ht⟩ := h
    rw [he]
    exact ⟨(E.outer_neg _).mpr hp,by rw [E.pack_neg P hp]; exact ht⟩

theorem integral_shows (hg : E.Outer G) (hv : (E.pack hg).v = 1) :
    Shows ((E.pack hg).u,1) G :=
  ⟨hg,1,by simp,by simp [hv]⟩

end Rudin.Elliptic.Ladder
