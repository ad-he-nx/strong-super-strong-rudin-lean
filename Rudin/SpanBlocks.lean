/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.SpanResult

@[expose] public section


/-!
Use a verified maximum on blocks of length 155 inside a single
residue class. The last, shorter block uses the exact reference
count from length six onwards. Shorter lengths use their own length.
-/
namespace Rudin.Span.Blocks
open Finset RudinABC Layers
variable {n q a d : ℕ} {v : ℕ → ℕ}

def tailCap (u : ℕ) := (0x14141414141414141413131313131313131313131313131313131313121212121212121212111111111111111111111111111111111110101010101010100f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0e0e0e0e0e0e0e0d0d0d0d0d0d0d0d0d0d0d0d0d0c0c0c0c0c0c0b0b0b0b0b0b0b0b0b0b0b0a0a0a0a0a090909090909090909080808080707070707070706060605050505050404050403020100 >>> (8*u)) % 256

set_option maxHeartbeats 1500000 in
theorem cap_table : ∀ i : Fin 155,
    (i.val < 6 → i.val ≤ tailCap i.val) ∧ (6 ≤ i.val → i.val ≤ pos (tailCap i.val)) := by
  decide +kernel

def ceiling (u : ℕ) := 20*(u/155) + tailCap (u%155)
def bound (n d : ℕ) := ceiling (pos n/d+1)

theorem split (l k : ℕ) (Q A : ℤ) :
    QZ (l+k) Q A ≤ QZ l Q A + QZ k Q (Q*l+A) := by
  let L := squareIndices l Q A
  let R := squareIndices k Q (Q*l+A)
  let f (i : ℕ) := l+i
  have sub : squareIndices (l+k) Q A ⊆ L ∪ R.image f := by
    intro i hi
    obtain ⟨le,hit⟩ := (mem_squareIndices _ _ _ _).mp hi
    rw [mem_union]
    by_cases h : i < l
    · exact Or.inl ((mem_squareIndices _ _ _ _).mpr ⟨h,hit⟩)
    refine Or.inr (mem_image.mpr ⟨i-l,?_,show l+(i-l) = i by omega⟩)
    apply (mem_squareIndices _ _ _ _).mpr
    refine ⟨by omega,?_⟩
    rw [Nat.cast_sub (by omega : l ≤ i),
      show Q*((i:ℤ)-l)+(Q*l+A) = Q*i+A by ring]
    exact hit
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left card_image_le _))

theorem remainder (init : Initial 21) {Q : ℤ} (hq : 0 < Q) (A : ℤ)
    {u : ℕ} (h : u < 155) : QZ u Q A ≤ tailCap u := by
  have z : (u < 6 → u ≤ tailCap u) ∧ (6 ≤ u → u ≤ pos (tailCap u)) :=
    cap_table ⟨u,h⟩
  by_cases low : u < 6
  · exact (QZ_le_length _ _ _).trans (z.1 low)
  have he := Initial.maximum (k:=20) init (by decide) (by omega : 6 ≤ u)
    (by rw [show pos 20=155 by decide]; omega)
  apply (le_Qmax _ _ hq).trans
  rw [he]
  exact le_of_not_gt fun bad => (z.2 (by omega)).not_gt ((more_iff _ _).mp bad)

theorem blocks (init : Initial 21) {Q : ℤ} (hq : 0 < Q) (A : ℤ)
    (u : ℕ) : QZ u Q A ≤ ceiling u := by
  induction u using Nat.strong_induction_on generalizing A with
  | h u ih =>
    by_cases lt : u < 155
    · rw [ceiling,Nat.div_eq_of_lt lt,Nat.mod_eq_of_lt lt,mul_zero,zero_add]
      exact remainder init hq A lt
    have first : QZ 155 Q A ≤ 20 := by
      apply (le_Qmax _ _ hq).trans
      rw [Initial.maximum (k:=20) init (by decide) (by decide : 6 ≤ 155) (by decide)]
      exact le_of_not_gt fun bad => (by decide : ¬ pos 20 < 155) ((more_iff _ _).mp bad)
    have h := (split 155 (u-155) Q A).trans
      (Nat.add_le_add first (ih (u-155) (by omega) (Q*155+A)))
    rw [Nat.add_sub_of_le (by omega : 155 ≤ u)] at h
    apply h.trans
    unfold ceiling
    rw [show (u-155)%155 = u%155 by omega]
    omega

theorem single (init : Initial 21) (r : Rival n q a v) (hd : 0 < d)
    (S : Finset ℕ) (inside : ∀ i ∈ S, i ≤ n)
    (same : ∀ i ∈ S, ∀ j ∈ S, v i % d = v j % d) : S.card ≤ bound n d := by
  by_cases emp : S.card = 0
  · rw [emp]; exact Nat.zero_le _
  obtain ⟨j,hj⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  let f (i : ℕ) := v i / d
  have inj : Set.InjOn f (↑S : Set ℕ) := by
    intro x hx y hy e
    have ex := Nat.mod_add_div (v x) d
    change v x / d = v y / d at e
    rw [same _ hx _ hy,e,Nat.mod_add_div] at ex
    rcases lt_trichotomy x y with hxy|hxy|hxy
    · exact False.elim ((r.rise x y hxy (inside y hy)).ne ex.symm)
    · exact hxy
    · exact False.elim ((r.rise y x hxy (inside x hx)).ne ex)
  let Q : ℤ := (q:ℤ)*d
  let A : ℤ := (q:ℤ)*(v j % d : ℕ)+a
  have sub : S.image f ⊆ squareIndices (pos n/d+1) Q A := by
    intro t ht
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
    have hi' := inside i hi
    apply (mem_squareIndices _ _ _ _).mpr
    refine ⟨Nat.lt_succ_of_le (Nat.div_le_div_right ((r.le hi' le_rfl).trans r.short)),?_⟩
    have eq : Q * (f i:ℤ) + A = (q:ℤ)*(v i:ℤ)+a := by
      unfold Q A f
      rw [←same i hi j hj,mul_assoc,←Nat.cast_mul,←add_assoc,←mul_add,
        ←Nat.cast_add,add_comm (d * _),Nat.mod_add_div]
    rw [eq]
    exact r.hit i hi'
  have H := card_le_card sub
  rw [card_image_of_injOn inj] at H
  have hq : 0 < Q := mul_pos (by have := r.step; omega) (by omega)
  exact H.trans (blocks init hq A _)

def third (n d : ℕ) := bound n (d*3) + bound n (d*9)

theorem split3 (init : Initial 21) (r : Rival n q a v) (hd : 0 < d)
    (h3 : d.Coprime 3) (cp : Nat.Coprime 3 q)
    (S : Finset ℕ) (inside : ∀ i ∈ S, i ≤ n)
    (same : ∀ i ∈ S, ∀ j ∈ S, v i % d = v j % d) : S.card ≤ third n d := by
  let P (i : ℕ) := (q*v i + a)%3 = 1
  have up : (S.filter P).card ≤ bound n (d*3) := by
    apply single init r (by omega) _ (fun i hi => inside i (mem_filter.mp hi).1)
    intro i hi j hj
    obtain ⟨hi',ei⟩ := mem_filter.mp hi
    obtain ⟨hj',ej⟩ := mem_filter.mp hj
    exact (Nat.modEq_and_modEq_iff_modEq_mul h3).mp
      ⟨same i hi' j hj', Nat.ModEq.cancel_left_of_coprime cp
        (Nat.ModEq.add_right_cancel' a (show q*v i+a ≡ q*v j+a [MOD 3] from ei.trans ej.symm))⟩
  have low : (S.filter (fun i => ¬P i)).card ≤ bound n (d*9) := by
    have zero (i) (hi : i ∈ S.filter (fun i => ¬P i)) : (q*v i+a)%9=0 :=
      (square_three (natural_hit r (inside i (mem_filter.mp hi).1))).resolve_left
        (mem_filter.mp hi).2
    apply single init r (by omega) _ (fun i hi => inside i (mem_filter.mp hi).1)
    intro i hi j hj
    exact (Nat.modEq_and_modEq_iff_modEq_mul (show d.Coprime 9 from h3.pow_right 2)).mp
      ⟨same i (mem_filter.mp hi).1 j (mem_filter.mp hj).1,
        Nat.ModEq.cancel_left_of_coprime (show Nat.Coprime 9 q from cp.pow_left 2)
          (Nat.ModEq.add_right_cancel' a ((zero i hi).trans (zero j hj).symm))⟩
  exact (card_filter_add_card_filter_not (s:=S) P).symm.trans_le (Nat.add_le_add up low)

end Rudin.Span.Blocks
