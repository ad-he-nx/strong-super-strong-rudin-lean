/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.KummerFrame

@[expose] public section


namespace Rudin.Elliptic.Split
open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.Point Real

variable (E : Split) {P : E.Pt}

theorem finite_rep (hp : E.Outer P) (h : P ≠ 0) :
    P.xRep = ![((E.pack hp).u:ℚ)/(E.pack hp).v,1] := by
  cases P with
  | zero => exact (h rfl).elim
  | some x y hx =>
    have hh := E.pack_finite hp (xRep_some hx)
    have hn : ((E.pack hp).v:ℚ) ≠ 0 := by
      intro he
      rw [he,mul_zero] at hh
      exact (by exact_mod_cast (E.pack hp).up.ne' : ((E.pack hp).u:ℚ) ≠ 0) hh
    rw [xRep_some,hh,mul_div_cancel_right₀ _ hn]

theorem northcott (H : ℝ) : {P : E.Pt | E.Outer P ∧ E.height P ≤ H}.Finite := by
  obtain ⟨N,hN⟩ := exists_nat_gt (exp (H+E.error))
  let I := Set.Icc (0:ℤ) (N:ℤ)
  let S (x y : ℤ) := {P : E.Pt | P.xRep = ![(x:ℚ)/y,1]}
  have hi : I.Finite := Set.finite_Icc _ _
  have hs : (⋃ x ∈ I, ⋃ y ∈ I, S x y).Finite :=
    hi.biUnion fun x _ => hi.biUnion fun y _ => finite_preimage_xRep _
  apply (hs.insert 0).subset
  rintro P ⟨hp,hu⟩
  rcases eq_or_ne P 0 with hz|hz
  · exact Or.inl hz
  have hh := (E.height_estimate hp).1.trans hu
  rw [E.ht_pack hp,Coord.h] at hh
  have h₁ := exp_le_exp.mpr (by linarith : log ((E.pack hp).u:ℝ) ≤ H+E.error)
  rw [exp_log (E.pack hp).hp] at h₁
  have h₂ : (E.pack hp).u ≤ N := by exact_mod_cast (h₁.trans hN.le)
  have h₃ : (E.pack hp).v ≤ (E.pack hp).u :=
    (le_mul_of_one_le_left (E.pack hp).vp (show 1 ≤ E.B from E.pos)).trans (E.pack hp).outer
  right
  refine Set.mem_iUnion₂.mpr ⟨(E.pack hp).u,⟨(E.pack hp).up.le,h₂⟩,?_⟩
  exact Set.mem_iUnion₂.mpr ⟨(E.pack hp).v,⟨(E.pack hp).vp,h₃.trans h₂⟩,E.finite_rep hp hz⟩

theorem collision {R : ℕ → E.Pt} {H : ℝ}
    (h : ∀ j, E.Outer (R j) ∧ E.height (R j) ≤ H) :
    ∃ i j : ℕ, i < j ∧ R i = R j := by
  obtain ⟨i,_,j,_,hne,he⟩ := Set.infinite_univ.exists_ne_map_eq_of_mapsTo
    (f:=R) (fun n _ => h n) (E.northcott H)
  rcases lt_or_gt_of_ne hne with hh|hh
  · exact ⟨i,j,hh,he⟩
  · exact ⟨j,i,hh,he.symm⟩

theorem outer_int (hp : E.Outer P) (k : ℤ) : E.Outer (k • P) := by
  cases k with
  | ofNat n => simpa using E.outer_mul hp n
  | negSucc n =>
    rw [Int.negSucc_eq,neg_smul,←Nat.cast_one (R:=ℤ),←Nat.cast_add,natCast_zsmul]
    exact (E.outer_neg _).mpr (E.outer_mul hp _)

theorem height_zero_multiple (hp : E.Outer P) (h : E.height P = 0) :
    ∃ k : ℕ, 0 < k ∧ k • P = 0 := by
  obtain ⟨i,j,hij,he⟩ := E.collision (R:=fun k => k • P) (H:=0)
    (fun k => ⟨E.outer_mul hp k,by rw [E.height_mul hp,h,mul_zero]⟩)
  refine ⟨j-i,by omega,?_⟩
  apply add_right_cancel (b:=i • P)
  rw [←add_nsmul,Nat.sub_add_cancel hij.le,zero_add]
  exact he.symm

end Rudin.Elliptic.Split
