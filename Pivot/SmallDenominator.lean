module

public import Pivot.SmallSigned
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
Extract the affine Kummer classes of a point from the triple of
numerators, retaining coprimality at every prime for local filtering.
-/
set_option autoImplicit false
namespace RudinEC.SignData

variable {U V A Z : ℤ} {x : ℚ}

lemma frac_sq (zp : 0 < Z) (prim : IsCoprime A Z) (sq : IsSquare ((A:ℚ)/Z)) :
    IsSquare A ∧ IsSquare Z := by
  have h := Int.isCoprime_iff_nat_coprime.mp prim
  obtain ⟨p,q⟩ := Rat.isSquare_iff.mp sq
  rw [Rat.num_div_eq_of_coprime zp h] at p
  exact ⟨p, Rat.den_div_eq_of_coprime zp h ▸
    (Int.isSquare_natCast_iff.mpr q : IsSquare (((A:ℚ)/Z).den:ℤ))⟩

theorem split_square (zp : 0 < Z) (prim : IsCoprime A Z)
    (sq : IsSquare (x*(x+U)*(x+V))) (e : (A:ℚ) = x*Z) :
    IsSquare (A*(A+U*Z)*(A+V*Z)) ∧ IsSquare Z := by
  have h := (prim.mul_left (prim.add_mul_right_left U)).mul_left (prim.add_mul_right_left V)
  apply frac_sq zp h
  have zn : (Z:ℚ) ≠ 0 := by exact_mod_cast zp.ne'
  obtain ⟨y,f⟩ := sq
  refine ⟨y*Z,?_⟩
  push_cast
  rw [e,div_eq_iff zn]
  calc
    _ = x*(x+U)*(x+V)*(Z:ℚ)^3 := by ring
    _ = _ := by rw [f]; ring

lemma witness {k r z : ℤ} (nz : (z:ℚ) ≠ 0) (e : x*(z:ℚ)^2 = (k:ℚ)*r^2) :
    ∃ t : ℚ, x = k*t^2 := by
  refine ⟨r/z,?_⟩
  rw [div_pow,← mul_div_assoc]
  exact (eq_div_iff (pow_ne_zero _ nz)).mpr e

theorem extract (lt : 0 < U) (uv : U < V) (sq : IsSquare (x*(x+U)*(x+V)))
    (x0 : x ≠ 0) (xu : x+U ≠ 0) (xv : x+V ≠ 0) :
    ∃ d : SignData, d.eligible U V ∧ d.locally U V ∧
      (∃ t : ℚ, x = d.u*t^2) ∧ (∃ t : ℚ, x+U = d.v*t^2) := by
  let A := x.num
  let Z : ℤ := x.den
  have zp : 0 < Z := Int.natCast_pos.mpr x.den_pos
  have zn : (Z:ℚ) ≠ 0 := by exact_mod_cast zp.ne'
  have pr : IsCoprime A Z := Int.isCoprime_iff_nat_coprime.mpr
    (by simpa only [Z,A,Int.natAbs_natCast] using x.reduced)
  have e : (A:ℚ) = x*Z := by
    apply (div_eq_iff zn).mp
    simpa only [A,Z,Int.cast_natCast] using x.num_div_den
  have e' (k : ℤ) : ((A+k*Z:ℤ):ℚ) = (x+k)*Z := by push_cast; rw [e,add_mul]
  have nn (k : ℤ) (ne : x+k ≠ 0) : A+k*Z ≠ 0 := by
    have h := mul_ne_zero ne zn
    rw [← e' k] at h
    exact_mod_cast h
  have a : A ≠ 0 := by simpa using nn 0 (by simpa)
  obtain ⟨abc,ws⟩ := split_square zp pr sq e
  obtain ⟨d,h,l,m,n,f,g,k⟩ :=
    signed_factors lt uv zp a (nn U xu) (nn V xv) rfl rfl pr abc
  obtain ⟨z,w⟩ := ws.exists_sq
  have zz : (z:ℚ) ≠ 0 := fun h => zn (by rw [w,Int.cast_pow,h]; simp)
  refine ⟨d,h,⟨l,m,n,z,by rw [← f,← w];exact pr,by rw [← f,← w,g],by rw [← f,← w,k]⟩,
    witness (r:=l) zz ?_,witness (r:=m) zz ?_⟩
  · rw [← Int.cast_pow,← w,← e,f,Int.cast_mul,Int.cast_pow]
  · rw [← Int.cast_pow,← w,← e',g,Int.cast_mul,Int.cast_pow]

end RudinEC.SignData
