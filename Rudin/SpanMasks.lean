/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.SpanQuartet

@[expose] public section


/-! A table entry contains arithmetic data for excluding the last
position z after the relative positions 0,x,y. Both orientations of
the progression are allowed. A failed check never removes a point. -/
namespace Rudin.Span
open Elliptic

abbrev Masks := ℕ → ℕ → ℕ

def ValidMasks (P : Parameters) (D : Masks) : Prop :=
  ∀ ⦃n : ℕ⦄ ⦃q a : ℤ⦄ ⦃v : ℕ → ℕ⦄, Rival n q a v → ValueBound n q a v P.H →
    P.B ≤ q.natAbs → ∀ ⦃l m : ℕ⦄, m ≤ n → v m - v l ≤ P.W → P.J ≤ m+1-l →
    ∀ ⦃i j k t : ℕ⦄, l ≤ i → i < j → j < k → k < t → t ≤ m →
    (D (v j-v i) (v k-v i)).testBit (v t-v i) = false

structure Entry where
  p : Pattern
  d : ℤ
  z : ℕ
  j : ℕ
  L : ℕ
  M : ℕ
  mods : List ℕ

abbrev Book := ℕ → ℕ → List Entry

namespace Entry

def check (e : Entry) (P : Parameters) (x y : ℕ) :=
  @decide (Aligned e.p e.d x y e.z ∨ Aligned e.p (-e.d) x y e.z)
    (by unfold Aligned; infer_instance) &&
  arithmetic P e.p e.d e.j e.L e.M e.mods

def mask (P : Parameters) (x y : ℕ) : List Entry → ℕ
  | [] => 0
  | e :: es => (if e.check P x y then 2^e.z else 0) ||| mask P x y es

theorem marked {P : Parameters} {x y z : ℕ} {es : List Entry}
    (h : (mask P x y es).testBit z = true) :
    ∃ e : Entry, e.z = z ∧ e.check P x y = true := by
  induction es with
  | nil => simp [mask] at h
  | cons e es ih =>
    rw [mask,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h|h
    · split at h
      next ok =>
        rw [Nat.testBit_two_pow,decide_eq_true_eq] at h
        exact ⟨e,by omega,ok⟩
      next => simp at h
    · exact ih h

def compile (P : Parameters) (book : Book) : Masks := fun x y => mask P x y (book x y)

theorem sound (P : Parameters) (book : Book) : ValidMasks P (compile P book) := by
  intro n q a v r hc floor l m hm wide many i j k t li ij jk kt tm
  apply Bool.eq_false_iff.mpr
  intro hx
  obtain ⟨u,hz,ok⟩ := marked hx
  simp only [check,arithmetic,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨fits,⟨⟨⟨⟨⟨⟨hd,hg⟩,hs⟩,ho⟩,hf⟩,hh⟩,test⟩⟩ := ok
  rw [hz] at fits
  have v₁ := r.rise i j ij (by omega)
  have v₂ := r.rise j k jk (by omega)
  have v₃ := r.rise k t kt (by omega)
  have cross (d : ℤ) (he : d = u.d ∨ d = -u.d)
      (align : Aligned u.p d (v j-v i) (v k-v i) (v t-v i)) : False := by
    have dn : d ≠ 0 := by omega
    rcases align with ⟨h₁,h₂,h₃⟩ | ⟨h₁,h₂,h₃⟩
    · have o : Occurs n v u.p i d :=
        ⟨by omega,dn,⟨j,by omega,by omega⟩,⟨k,by omega,by omega⟩,⟨t,by omega,by omega⟩⟩
      exact trial_exclusion o r hc floor hm li (by omega) wide many he
        (u.p.group_sound hg) hs ho hf hh test
    · have o : Occurs n v u.p t d :=
        ⟨by omega,dn,⟨k,by omega,by omega⟩,⟨j,by omega,by omega⟩,⟨i,by omega,by omega⟩⟩
      exact trial_exclusion o r hc floor hm (by omega) tm wide many he
        (u.p.group_sound hg) hs ho hf hh test
  exact fits.elim (cross _ (Or.inl rfl)) (cross _ (Or.inr rfl))

end Entry

end Rudin.Span
