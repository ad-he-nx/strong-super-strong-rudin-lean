/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.LocalTwist

@[expose] public section


namespace Rudin.Elliptic.Pattern
open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.Point
variable (p : Pattern) {d e : ℕ} {R : p.E.Pt} {x : ℚ}

def fourth := p.c*(p.c-p.a)

theorem fourth_rep : (p.P+p.E.tors).xRep = ![(p.fourth:ℚ),1] := by
  have hn : (p.base:ℚ) ≠ p.E.B := by exact_mod_cast p.base_gt.ne'
  unfold P Split.tors
  rw [p.E.chord_add _ _ hn]
  congr 1
  unfold Split.chord
  rw [div_eq_iff (pow_ne_zero 2 (sub_ne_zero.mpr hn))]
  unfold Split.T
  rw [base,scale,fourth,B_eq,C_eq]
  push_cast
  ring

def matchesAt (d e : ℕ) (u : ℤ) := sq (u*d) && sq ((u-p.E.C)*e)

def known (d e : ℕ) :=
  sq d && sq e || p.matchesAt d e p.E.B || p.matchesAt d e p.base || p.matchesAt d e p.fourth

theorem transfer {u v : ℚ} (hd : 0 < d) (hu : IsSquare (u*d)) (hv : IsSquare (v*d)) :
    IsSquare (u*v) := by
  have h : (0:ℚ) < d := by exact_mod_cast hd
  rw [show u*v = (u*d*(v*d))/(d:ℚ)^2 by field_simp]
  exact (hu.mul hv).div (IsSquare.sq _)

theorem matches_sound (hr : p.E.Outer R) (hx : R.xRep = ![x,1]) (hd : 0 < d) (he : 0 < e)
    (hu : IsSquare (x*d)) (hv : IsSquare ((x-p.E.C)*e)) {Q : p.E.Pt} (hq : p.E.Outer Q)
    {t : ℤ} (hz : Q.xRep = ![(t:ℚ),1]) (h : p.matchesAt d e t = true) :
    p.E.Twice (R-Q) := by
  rw [matchesAt,Bool.and_eq_true,sq_iff,sq_iff] at h
  push_cast at h
  exact (p.E.kummer hr hq hx hz).mpr ⟨transfer hd hu h.1,transfer he hv h.2⟩

theorem known_sound (hr : p.E.Outer R) (hx : R.xRep = ![x,1]) (hd : 0 < d) (he : 0 < e)
    (hu : IsSquare (x*d)) (hv : IsSquare ((x-p.E.C)*e)) (h : p.known d e = true) :
    p.E.Twice R ∨ p.E.Twice (R-p.E.tors) ∨ p.E.Twice (R-p.P) ∨ p.E.Twice (R-p.P-p.E.tors) := by
  simp only [known,Bool.or_eq_true,Bool.and_eq_true] at h
  rcases h with ((⟨h₁,h₂⟩|h)|h)|h
  · left
    rw [sq_iff,Int.cast_natCast] at h₁ h₂
    have hu' : IsSquare x := by simpa using transfer (v:=1) hd hu (by simpa using h₁)
    have hv' : IsSquare (x-p.E.C) := by simpa using transfer (v:=1) he hv (by simpa using h₂)
    obtain ⟨y,h,_⟩ := p.E.finite_point hx
    have hl : (p.E.B:ℚ) ≤ x := by simpa [Split.Outer,hx] using hr
    exact p.E.halve hr hx hu' (p.E.third_square h hl hu' hv') hv'
  · exact Or.inr (Or.inl (p.matches_sound hr hx hd he hu hv p.E.tors_outer p.E.tors_rep h))
  · exact Or.inr (Or.inr (Or.inl (p.matches_sound hr hx hd he hu hv p.outer_P p.rep_P h)))
  · right; right; right
    rw [sub_sub]
    exact p.matches_sound hr hx hd he hu hv (p.E.outer_add p.outer_P p.E.tors_outer) p.fourth_rep h

end Rudin.Elliptic.Pattern
