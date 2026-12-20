/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Targets

@[expose] public section


/-! Odd steps reduce to smaller numbers of hits even when the last
position may coincide with the benchmark. We keep all intermediate
counts over integers to avoid any restriction on the initial term. -/
namespace Rudin.Span
open RudinABC Finset
variable {n q a k d : ℕ} {v : ℕ → ℕ}

theorem square_residue {b : ℕ} (h : IsSquare b) :
    b % 8 = 1 ∨ b % 4 = 0 := by
  obtain ⟨x,rfl⟩ := h
  have H : ∀ i : Fin 8, i.val * i.val % 8 = 1 ∨ i.val * i.val % 8 = 0 ∨
      i.val * i.val % 8 = 4 := by decide
  have u := H ⟨x%8,by omega⟩
  have e := Nat.mul_mod x x 8
  change x%8*(x%8)%8 = 1 ∨ x%8*(x%8)%8 = 0 ∨ x%8*(x%8)%8 = 4 at u
  omega

theorem natural_hit (r : Rival n q a v) {i : ℕ} (hi : i ≤ n) :
    IsSquare (q * v i + a) :=
  (isSquare_intNatCast_iff _).mp (by push_cast; exact r.hit i hi)

theorem odd_width (h : 8 ≤ n) : pos n < 8 * pos (n/2) := by
  have lo : 13 ≤ root (n/2) := by unfold root; omega
  have hi : root n ≤ 2*root (n/2)+4 := by unfold root; omega
  nlinarith only [root_sq n,root_sq (n/2),Nat.pow_le_pow_left hi 2,
    Nat.mul_le_mul_right (root (n/2)) lo,lo]

theorem even_width (n : ℕ) : pos n < 4 * pos ((n+1)/2) ∨ n ≤ 1 := by
  by_cases hn : n ≤ 1
  · exact Or.inr hn
  left
  have hi : root n + 1 ≤ 2*root ((n+1)/2) := by unfold root; omega
  have lo : 7 ≤ root n := by unfold root; omega
  nlinarith only [root_sq n,root_sq ((n+1)/2),Nat.pow_le_pow_left hi 2,lo]

theorem class_bound (r : Rival n q a v) (hs : Excluded k) (hk : 4 ≤ k)
    (hd : 0 < d) (width : pos n < d * pos k)
    (S : Finset ℕ) (inside : ∀ i ∈ S, i ≤ n)
    (same : ∀ i ∈ S, ∀ j ∈ S, v i % d = v j % d) : S.card ≤ k := by
  by_contra! h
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
  have sub : S.image f ⊆ squareIndices (pos k) Q A := by
    intro t ht
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
    have hi' := inside i hi
    apply (mem_squareIndices _ _ _ _).mpr
    refine ⟨(Nat.div_lt_iff_lt_mul hd).mpr ?_,?_⟩
    · rw [mul_comm]
      exact ((r.le hi' le_rfl).trans r.short).trans_lt width
    · have eq : Q * (f i:ℤ) + A = (q:ℤ)*(v i:ℤ)+a := by
        unfold Q A f
        rw [←same i hi j hj,mul_assoc,←Nat.cast_mul,←add_assoc,←mul_add,
          ←Nat.cast_add,add_comm (d * _),Nat.mod_add_div]
      rw [eq]
      exact r.hit i hi'
  have H := card_le_card sub
  rw [card_image_of_injOn inj] at H
  have hq : 0 < Q := mul_pos (by have := r.step; omega) (by omega)
  have he := (rigidity hs hk (N:=pos k) (a:=A) (by omega) hq (h.trans_le H)).1
  omega

theorem no_odd (r : Rival n q a v) (hn : 8 ≤ n)
    (ih : ∀ k, 4 ≤ k → k < n → Excluded k) (odd : Odd q) : False := by
  let P (i : ℕ) := (q * v i + a) % 8 = 1
  let I := range (n+1)
  have cq := Nat.coprime_two_left.mpr odd
  have up : (I.filter P).card ≤ n/2 := by
    refine class_bound r (ih _ (by omega) (by omega)) (by omega)
      (by decide : 0 < 8) (odd_width hn) _ ?_ ?_
    · intro i hi
      exact Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hi).1)
    · intro i hi j hj
      have ei : (q*v i+a)%8=1 := (mem_filter.mp hi).2
      have ej : (q*v j+a)%8=1 := (mem_filter.mp hj).2
      exact Nat.ModEq.cancel_left_of_coprime (show Nat.gcd 8 q = 1 from cq.pow_left 3)
        (Nat.ModEq.add_right_cancel' a (ei.trans ej.symm))
  have low : (I.filter (fun i => ¬ P i)).card ≤ (n+1)/2 := by
    have ins (i : ℕ) (hi : i ∈ I.filter (fun i => ¬ P i)) : i ≤ n :=
      Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hi).1)
    have even (i : ℕ) (hi : i ∈ I.filter (fun i => ¬ P i)) :
        (q*v i+a)%4=0 := (square_residue (natural_hit r (ins i hi))).resolve_left
          (mem_filter.mp hi).2
    refine class_bound r (ih _ (by omega) (by omega)) (by omega)
      (by decide : 0 < 4) ((even_width n).resolve_right (by omega)) _ ins ?_
    intro i hi j hj
    exact Nat.ModEq.cancel_left_of_coprime (show Nat.gcd 4 q = 1 from cq.pow_left 2)
      (Nat.ModEq.add_right_cancel' a ((even i hi).trans (even j hj).symm))
  have sum := card_filter_add_card_filter_not (s:=I) P
  rw [show I.card = n+1 from card_range _] at sum
  omega

end Rudin.Span
