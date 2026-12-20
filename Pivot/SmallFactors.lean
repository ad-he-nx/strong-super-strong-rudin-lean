module

public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Elementary enumeration of the possible triples of square classes. -/
set_option autoImplicit false

namespace RudinEC

variable {x y z : ℕ}

lemma cancel_square_factor (z0 : z ≠ 0) (prod : IsSquare (z^2*x)) : IsSquare x := by
  obtain ⟨r,e⟩ := prod.exists_sq
  have dz : z^2 ∣ r^2 := ⟨x,e.symm⟩
  obtain ⟨s,rfl⟩ := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp dz
  rw [mul_pow] at e
  exact ⟨s,(mul_left_cancel₀ (pow_ne_zero 2 z0) e).trans (pow_two _)⟩

lemma sqfree_div (hx : Squarefree x) (prod : IsSquare (x*y)) : x ∣ y := by
  obtain ⟨r,e⟩ := prod.exists_sq
  have dx : x ∣ r^2 := ⟨y,e.symm⟩
  have dy := (hx.dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp dx
  have f : x*x ∣ x*y := e.symm ▸ (by rw [pow_two]; exact mul_dvd_mul dy dy : x*x ∣ r^2)
  exact (mul_dvd_mul_iff_left hx.ne_zero).mp f

lemma sqfree_unique (hx : Squarefree x) (hy : Squarefree y) (prod : IsSquare (x*y)) : x=y :=
  Nat.dvd_antisymm (sqfree_div hx prod) (sqfree_div hy (by rwa [mul_comm]))

theorem three_factors {A B C : ℕ} (p : 0 < A) (q : 0 < B) (r : 0 < C)
    (sq : IsSquare (A*B*C)) :
    ∃ a b c l m n : ℕ,
      Squarefree a ∧ Squarefree b ∧ Squarefree c ∧
      a.Coprime b ∧ a.Coprime c ∧ b.Coprime c ∧
      A = a*b*l^2 ∧ B = a*c*m^2 ∧ C = b*c*n^2 := by
  obtain ⟨x,l,xp,lp,ea,sx⟩ := Nat.sq_mul_squarefree_of_pos p
  obtain ⟨y,m,yp,mp,eb,sy⟩ := Nat.sq_mul_squarefree_of_pos q
  obtain ⟨z,n,_,np,ec,sz⟩ := Nat.sq_mul_squarefree_of_pos r
  let a := x.gcd y
  let b := x/a
  let c := y/a
  have ap : 0 < a := (Nat.gcd_ne_zero_left xp.ne').bot_lt
  have ex : a*b = x := Nat.mul_div_cancel' (Nat.gcd_dvd_left x y)
  have ey : a*c = y := Nat.mul_div_cancel' (Nat.gcd_dvd_right x y)
  have bc : b.Coprime c := Nat.coprime_div_gcd_div_gcd ap
  obtain ⟨ab,sa,sb⟩ := Nat.squarefree_mul_iff.mp (show Squarefree (a*b) by rwa [ex])
  obtain ⟨ac,_,sc⟩ := Nat.squarefree_mul_iff.mp (show Squarefree (a*c) by rwa [ey])
  have uv : A = a*b*l^2 := by rw [ex,mul_comm]; exact ea.symm
  have uw : B = a*c*m^2 := by rw [ey,mul_comm]; exact eb.symm
  have prod : IsSquare ((a*l*m*n)^2*(b*c*z)) := by
    rw [show (a*l*m*n)^2*(b*c*z) = A*B*C by rw [uv,uw,←ec]; ring]
    exact sq
  have s := cancel_square_factor
    (mul_ne_zero (mul_ne_zero (mul_ne_zero ap.ne' lp.ne') mp.ne') np.ne') prod
  have e := sqfree_unique (Nat.squarefree_mul_iff.mpr ⟨bc,sb,sc⟩) sz s
  refine ⟨a,b,c,l,m,n,sa,sb,sc,ab,ac,bc,uv,uw,?_⟩
  rw [e,mul_comm]
  exact ec.symm

end RudinEC
