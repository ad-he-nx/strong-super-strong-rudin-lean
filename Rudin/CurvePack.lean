/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Tangent

@[expose] public section


namespace Rudin.Elliptic.Split
open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.Point
variable (E : Split) {P Q : E.Pt}

theorem pack_neg (P : E.Pt) (hp : E.Outer P) :
    E.pack ((E.outer_neg P).mpr hp) = E.pack hp := by
  apply E.pack_eq
  rw [E.ratio_neg]
  exact E.encode hp

theorem pack_double (h : E.Outer P) : E.pack (E.outer_double h) = (E.pack h).double := by
  let z := E.pack h
  have he := E.ratio_double h
  rw [E.encode h] at he
  change E.ratio (P+P)*(1-E.B*E.C*((z.v:ℚ)/z.u)^2)^2 =
      4*((z.v:ℚ)/z.u)*(1-E.B*((z.v:ℚ)/z.u))*(1-E.C*((z.v:ℚ)/z.u)) at he
  have hu : (0:ℚ) < z.u := by exact_mod_cast z.up
  have hf : E.ratio (P+P)*(z.f:ℚ) = (z.k:ℚ) := by
    unfold Coord.f Coord.k F K
    push_cast
    field_simp at he
    linarith only [he]
  have hg : (0:ℚ) < z.gcd := by exact_mod_cast z.gp
  have hn : (0:ℚ) < z.double.u := by exact_mod_cast z.double.up
  apply E.pack_eq
  apply (eq_div_iff hn.ne').mpr
  apply mul_right_cancel₀ hg.ne'
  rw [mul_assoc,←Int.cast_mul,←Int.cast_mul,z.num,z.den]
  exact hf

theorem pack_finite {x : ℚ} (h : E.Outer P) (he : P.xRep = ![x,1]) :
    ((E.pack h).u:ℚ) = x*(E.pack h).v := by
  have hx : (E.B:ℚ) ≤ x := by simpa [Outer,he] using h
  have hb : (0:ℚ) < E.B := by exact_mod_cast E.pos
  have hu : (0:ℚ) < (E.pack h).u := by exact_mod_cast (E.pack h).up
  have he' := E.encode h
  unfold ratio at he'
  rw [he] at he'
  change 1/x = ((E.pack h).v:ℚ)/(E.pack h).u at he'
  rw [div_eq_div_iff (hb.trans_le hx).ne' hu.ne',one_mul,mul_comm _ x] at he'
  exact he'

theorem pack_step (j : ℕ) (h : E.Outer P) :
    ∃ hp : E.Outer ((2^j:ℕ) • P), E.pack hp = (E.pack h).step j := by
  induction j with
  | zero =>
    rw [pow_zero,one_smul]
    exact ⟨h,rfl⟩
  | succ j ih =>
    rw [pow_succ',mul_smul,two_smul]
    obtain ⟨hp,he⟩ := ih
    exact ⟨E.outer_double hp,by rw [E.pack_double hp,he,Coord.step_next]⟩

end Rudin.Elliptic.Split
