/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Generator
public import Rudin.Multipliers
public import Rudin.Sweep

@[expose] public section


namespace Rudin.Elliptic.Pattern
open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.Point
variable (p : Pattern)

def sq (z : ℤ) := decide (0 ≤ z) && Test.square z.natAbs

theorem sq_iff (z : ℤ) : sq z = true ↔ IsSquare (z:ℚ) := by
  rw [sq,Bool.and_eq_true,decide_eq_true_eq,Test.square_iff,Rat.isSquare_intCast_iff,
      ←Int.isSquare_natCast_iff]
  constructor
  · rintro ⟨h,hh⟩
    rwa [Int.natAbs_of_nonneg h] at hh
  · intro h
    have hh : 0 ≤ z := by obtain ⟨a,rfl⟩ := h; exact mul_self_nonneg a
    exact ⟨hh,by rwa [Int.natAbs_of_nonneg hh]⟩

def oddTest :=
  !(sq (p.b*p.c) && sq (p.a*p.c)) &&
  !(sq (p.c*(p.c-p.a)) && sq (p.c*(p.c-p.b)))

theorem odd_sound (h : p.oddTest = true) : p.E.OddClass p.P := by
  apply p.E.odd_class p.outer_P
  · rw [p.P_double_test]
    rintro ⟨h₁,h₂⟩
    have h₁' : sq (p.b*p.c) = true := (sq_iff _).mpr (by push_cast; exact h₁)
    have h₂' : sq (p.a*p.c) = true := (sq_iff _).mpr (by push_cast; exact h₂)
    simp [oddTest,h₁',h₂'] at h
  · rw [p.P_tors_test]
    rintro ⟨h₁,h₂⟩
    have h₁' : sq (p.c*(p.c-p.a)) = true := (sq_iff _).mpr (by push_cast; exact h₁)
    have h₂' : sq (p.c*(p.c-p.b)) = true := (sq_iff _).mpr (by push_cast; exact h₂)
    simp [oddTest,h₁',h₂'] at h

def candidate (u : ℤ) :=
  sq (u*p.base) && sq ((u-p.E.C)*(p.base-p.E.C)) && sq ((u-p.E.B)*(p.base-p.E.B))

variable {p} {G : p.E.Pt} {s : ℕ}

theorem fits (hg : p.E.Outer G) (hs : Odd s) (he : s • G = p.P) :
    p.candidate (p.E.pack hg).u = true := by
  let u := (p.E.pack hg).u
  obtain ⟨x,hx⟩ := (p.E.integer_iff hg).mp (parent_integral hg he)
  have he' := p.E.pack_finite hg hx
  rw [parent_integral hg he,Int.cast_one,mul_one] at he'
  have hu : G.xRep = ![(u:ℚ),1] := by unfold u; rw [he']; exact hx
  have ht : p.E.Twice (G-p.P) := by
    obtain ⟨k,hk⟩ := hs
    refine ⟨-(k • G),(p.E.outer_neg _).mpr (p.E.outer_mul hg k),?_⟩
    rw [←he,hk,add_nsmul,one_nsmul,mul_smul,two_nsmul]
    abel
  have hh := (p.E.kummer hg p.outer_P hu p.rep_P).mp ht
  have hb : (0:ℚ) < p.E.B := by exact_mod_cast p.E.pos
  have hc : (p.E.C:ℚ) < p.E.B := by exact_mod_cast p.E.large
  have hz : (p.E.B:ℚ) ≤ u := by simpa [Split.Outer,hu] using hg
  have hbase : (p.E.B:ℚ) < p.base := by exact_mod_cast p.base_gt
  obtain ⟨w,hw,_⟩ := p.E.finite_point hu
  have hB : IsSquare (((u:ℚ)-p.E.B)*((p.base:ℚ)-p.E.B)) := by
    have hd := hh.1.mul hh.2
    have h₁ := hb.trans_le hz
    have h₂ := hb.trans hbase
    have h₃ := sub_pos.mpr (hc.trans_le hz)
    have h₄ := sub_pos.mpr (hc.trans hbase)
    have ht : ((u:ℚ)-p.E.B)*((p.base:ℚ)-p.E.B) =
        (w^2*(p.scale:ℚ)^2)/(u*p.base*(((u:ℚ)-p.E.C)*(p.base-p.E.C))) := by
      rw [eq_div_iff (by positivity),p.E.equation.mp hw.1,p.E.equation.mp p.distinguished.1]
      ring
    rw [ht]
    exact ((IsSquare.sq _).mul (IsSquare.sq _)).div hd
  rw [candidate,Bool.and_eq_true,Bool.and_eq_true,sq_iff,sq_iff,sq_iff]
  push_cast
  exact ⟨hh,hB⟩

def parentFree (p : Pattern) := Test.scan (fun u =>
    if (u:ℤ) = p.base then true else !(p.candidate u))
    p.E.B.toNat (3*p.E.B^2-p.E.B).toNat

theorem generator_of_free (hc : p.c ≤ 2048) (ht : p.E.Clean)
    (hf : p.parentFree = true) (hg : p.E.Outer G) (hs : Odd s) (he : s • G = p.P) : G = p.P := by
  by_cases hv : s = 1
  · rwa [hv,one_smul] at he
  have hs' : 3 ≤ s := by obtain ⟨k,hk⟩ := hs; omega
  have hu := parent_bound hc hg hs' he
  have hn := other_parent hg hs' he (p.E.clean_pos ht p.outer_P p.P_not_two)
  have hl := (p.E.pack hg).outer
  rw [parent_integral hg he,mul_one] at hl
  have hh := p.E.pos
  have hz := (Test.scan_iff _ _ _).mp hf (p.E.pack hg).u.toNat (by omega) (by omega)
  rw [Int.toNat_of_nonneg (p.E.pack hg).up.le,ite_eq_right hn,fits hg hs he] at hz
  contradiction

end Rudin.Elliptic.Pattern
