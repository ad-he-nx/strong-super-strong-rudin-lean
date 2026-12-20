module

public import Pivot.MeanDefs

@[expose] public section

/-!
A separate envelope for each rotation. The signed triangles are those
of Pivot.Cover, with simultaneous reversal identified for counting.
-/
set_option autoImplicit false
noncomputable section

open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open RudinPivot
open scoped Classical

namespace RudinMean.Core

variable {q L : ℕ}

private abbrev Small := Bool × Bool × Bool

private def full (s : Small) : Sign := ![false,s.1,s.2.1,s.2.2]

private lemma row_neg (D : Data q L) (u : Idx → Qbar) :
    D.row (-u) = D.row u := by
  have neg (i j : Idx) : D.edge (-u) i j = -D.edge u i j := by
    simp only [Data.edge, Pi.neg_apply]
    ring
  simp only [Data.row,Data.u,Data.v,Data.t,neg,neg_mul_neg]

private lemma represent (D : Data q L) (d : Idx → Qbar) (s : Sign) :
    ∃ t : Small, T D d s = T D d (full t) := by
  cases hs : s 0
  · refine ⟨(s 1,s 2,s 3),?_⟩
    have he : full (s 1,s 2,s 3) = s := by
      funext i
      obtain rfl|rfl|rfl|rfl : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := idxCases i
      · exact hs.symm
      all_goals rfl
    rw [he]
  · let t : Small := (!(s 1),!(s 2),!(s 3))
    have he : full t = fun i ↦ !(s i) := by
      funext i
      obtain rfl|rfl|rfl|rfl : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := idxCases i
      · rw [hs]; rfl
      all_goals rfl
    have neg : flip d (full t) = -(flip d s) := by
      rw [he]
      funext i
      cases hi : s i <;> simp [RudinPivot.flip,hi]
    refine ⟨t,?_⟩
    unfold T
    rw [neg, row_neg]

lemma envelope {D : Data q L} {d : Idx → Qbar} (hd : D.Roots d)
    (w : Qbar) (k : Fin 3) (r : ∀ s, ((T D d s).rot k).Lift) :
    ∃ R : Finset Qbar, (∀ s i, (r s).a i / (r s).b ∈ R) ∧
       R.card ≤ 32 ∧ (∀ z ∈ R, safe z) ∧ inverseStable w R := by
  let rep (x : Small × Bool) := (r (full x.1)).a x.2 / (r (full x.1)).b
  have ok (x : Small × Bool) : safe (rep x) :=
    Tri.Lift.safe ((hd.flipped (full x.1)).good.rot k) (r (full x.1)) x.2
  have contains (σ : Qbar →+* Qbar) (s : Sign) (i : Bool) :
      ∃ y, σ ((r s).a i / (r s).b) = rep y := by
    obtain ⟨s',he⟩ := hd.stable σ s
    obtain ⟨u,hu⟩ := represent D d s'
    have hstep : Tri.map σ ((T D d s).rot k) = (T D d (full u)).rot k := by
      rw [Tri.mapRot,← hu]
      exact congrArg (fun z : Tri ↦ z.rot k) he
    have e : (σ ((r s).a i / (r s).b))^2 =
        ((r (full u)).a true / (r (full u)).b)^2 := by
      rw [← map_pow, (r s).ratio, (r (full u)).ratio, map_div₀, map_neg, ← hstep]
      rfl
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with eq|eq
    · exact ⟨(u,true),eq⟩
    refine ⟨(u,false),?_⟩
    change _ = (r (full u)).a false / (r (full u)).b
    rw [eq, (r (full u)).mate, neg_div]
  obtain ⟨R,mem,count,avoid,stable⟩ := makeCover w rep ok
    (fun σ x ↦ contains σ (full x.1) x.2)
  refine ⟨R,?_,?_,avoid,stable⟩
  · intro s i
    obtain ⟨t,h⟩ := contains (RingHom.id Qbar) s i
    change (r s).a i / (r s).b = rep t at h
    exact h.symm ▸ mem t
  · simpa [Small] using count

end RudinMean.Core
