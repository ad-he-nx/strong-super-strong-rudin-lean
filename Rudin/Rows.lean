/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Support

@[expose] public section


namespace Rudin.Elliptic

structure Row where
  x : ℕ
  y : ℕ
  z : ℕ
  deriving DecidableEq, Repr, BEq

namespace Row

def rev (t : Row) : Row := ⟨t.z-t.y,t.z-t.x,t.z⟩

def row (v : ℕ → ℕ) (i j k l : ℕ) : Row :=
  ⟨v j-v i,v k-v i,v l-v i⟩

def Valid (lo H : ℕ) (t : Row) : Prop :=
  ∀ ⦃n : ℕ⦄ ⦃q a : ℤ⦄ ⦃v : ℕ → ℕ⦄, lo ≤ n → v n ≤ H → Rival n q a v → Capped n q a v →
    ∀ ⦃i j k l⦄, i < j → j < k → k < l → l ≤ n →
      row v i j k l ≠ t ∧ row v i j k l ≠ t.rev

variable {lo H M : ℕ} {t : Row} {p : Pattern} {d : ℤ}

theorem certify (hr : p.Ready M) (hs : p.support d M H ≤ lo)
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
    exact (Nat.not_succ_le_self n) ((o.support_bound r hc hr hh (Or.inl rfl)).trans (hs.trans hn))
  · intro h
    simp only [row,rev,Row.mk.injEq] at h
    have o : Occurs n v p l (-d) :=
      ⟨hl,neg_ne_zero.mpr hd.ne',⟨k,by omega,by rw [mul_neg]; omega⟩,
      ⟨j,by omega,by rw [mul_neg]; omega⟩,⟨i,by omega,by rw [mul_neg]; omega⟩⟩
    exact (Nat.not_succ_le_self n) ((o.support_bound r hc hr hh (Or.inr rfl)).trans (hs.trans hn))

theorem restrict {l h : ℕ} (ht : Valid lo H t) (hl : lo ≤ l) (hh : h ≤ H) :
    Valid l h t :=
  fun _ _ _ _ hn hv r hc => ht (hl.trans hn) (hv.trans hh) r hc

def Checked (lo H : ℕ) (rows : List Row) := ∀ t ∈ rows, Valid lo H t

theorem cons {rows : List Row} (ht : Valid lo H t) (hr : Checked lo H rows) :
    Checked lo H (t::rows) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl|h
  · exact ht
  · exact hr _ h

theorem nil : Checked lo H [] := by intro x h; simp at h

end Row
end Rudin.Elliptic
