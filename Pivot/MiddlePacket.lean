module

public import Pivot.MiddleBudget

@[expose] public section

/-! Positive words and simultaneous signs modulo global reversal. -/
set_option autoImplicit false
noncomputable section
namespace RudinMiddle
open RudinShort

namespace Chart
variable {K : ℕ} (d : RudinShort.Chart K)

def turn (e : Fin K → Bool) : RudinShort.Chart K where
  S := d.S
  w := d.w
  bit p i := decide (d.bit p i = e i)
  pos := d.pos

def Fixed (U : Finset ℕ) (I : Finset (Fin K)) : Prop :=
  ∀ p ∈ U, ∃ a : Bool, ∀ i ∈ I, d.bit p i = a

theorem Fixed.subset {U : Finset ℕ} {I J : Finset (Fin K)}
    (same : Fixed d U I) (sub : J ⊆ I) : Fixed d U J := by
  intro p hp
  obtain ⟨b,hb⟩ := same p hp
  exact ⟨b,fun i hi => hb i (sub hi)⟩

theorem group (pos : 0 < K) (U : Finset ℕ) :
    ∃ I : Finset (Fin K), K ≤ 2^U.card * I.card ∧ Fixed d U I := by
  classical
  let v := (K-1)/(2^U.card)
  have room : Fintype.card (U → Bool)*v < Fintype.card (Fin K) := by
    rw [Fintype.card_fun,Fintype.card_coe,Fintype.card_bool,Fintype.card_fin]
    exact (Nat.mul_div_le _ _).trans_lt (by omega : K-1<K)
  obtain ⟨x,hx⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card (d.word U) room
  let I := Finset.univ.filter fun i => d.word U i = x
  have large : v < I.card := hx
  have gap := (Nat.div_lt_iff_lt_mul (by positivity : 0 < 2^U.card)).mp large
  refine ⟨I,by rw [Nat.mul_comm]; omega,?_⟩
  intro p hp
  refine ⟨x ⟨p,hp⟩,?_⟩
  intro i hi
  exact congrFun (Finset.mem_filter.mp hi).2 ⟨p,hp⟩

theorem paired (pos : 0 < K) (U : Finset ℕ) (non : 0 < U.card) :
    ∃ (e : Fin K → Bool) (I : Finset (Fin K)),
    K ≤ 2^(U.card-1)*I.card ∧ Fixed (turn d e) U I := by
  obtain ⟨p,hp⟩ := Finset.card_pos.mp non
  let e (i : Fin K) := d.bit p i
  obtain ⟨I,hI,fixed⟩ := group (turn d e) pos (U.erase p)
  rw [Finset.card_erase_of_mem hp] at hI
  refine ⟨e,I,hI,?_⟩
  intro t ht
  by_cases same : t=p
  · subst t
    exact ⟨true,fun i _ => by simp [turn,e]⟩
  · exact fixed t (Finset.mem_erase.mpr ⟨same,ht⟩)

theorem matching {e : Fin K → Bool} {U : Finset ℕ} {I : Finset (Fin K)}
    (fixed : Fixed (turn d e) U I) {i j : Fin K} (hi : i ∈ I) (hj : j ∈ I)
    {p : ℕ} (hp : p ∈ U) :
    d.bit p i = d.bit p j ↔ e i = e j := by
  obtain ⟨b,hb⟩ := fixed p hp
  have a := (hb i hi).trans (hb j hj).symm
  change decide (d.bit p i = e i) = decide (d.bit p j = e j) at a
  exact (show ∀ x y u v : Bool, decide (x=u) = decide (y=v) → (x=y ↔ u=v) by decide)
    (d.bit p i) (d.bit p j) (e i) (e j) a

end Chart
end RudinMiddle
