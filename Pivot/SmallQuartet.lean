module

public import Pivot.SmallCurve
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr

@[expose] public section

/-!
A translated quartet may have been reflected. Keep the signed difference
and positive roots at all four marks. The same curve and point T work for
all translations and all scales.
-/
set_option autoImplicit false
noncomputable section
namespace RudinEC

structure Quad where
  b : ℤ
  c : ℤ
  d : ℤ
  h : ℤ
  q : ℤ
  r : ℤ
  s : ℤ
  t : ℤ
  w : ℤ
  b0 : 0 < b
  bc : b < c
  cd : c < d
  h0 : 0 < h
  width : h*d ≤ 50
  nz : q ≠ 0
  step : |q| < 2^6000
  r0 : 0 < r
  s0 : 0 < s
  t0 : 0 < t
  w0 : 0 < w
  rb : s^2 = r^2 + h*b*q
  rc : t^2 = r^2 + h*c*q
  rd : w^2 = r^2 + h*d*q

namespace Quad
open WeierstrassCurve

variable (F : Quad)

def u := F.b*(F.d-F.c)
def v := F.c*(F.d-F.b)
def B := F.b*F.c
def H := F.h*F.b*F.c*F.d

theorem c0 : 0 < F.c := F.b0.trans F.bc
theorem d0 : 0 < F.d := F.c0.trans F.cd
theorem d50 : F.d ≤ 50 :=
  (le_mul_of_one_le_left F.d0.le (show 1 ≤ F.h from F.h0)).trans F.width

theorem Bpos : 0 < F.B := mul_pos F.b0 F.c0
theorem Hpos : 0 < F.H := mul_pos (mul_pos (mul_pos F.h0 F.b0) F.c0) F.d0
theorem upos : 0 < F.u := mul_pos F.b0 (sub_pos.mpr F.cd)
theorem ult : F.u < F.v := by
  have e : F.v - F.u = F.d*(F.c-F.b) := by unfold u v; ring
  rw [← sub_pos,e]
  exact mul_pos F.d0 (sub_pos.mpr F.bc)
theorem vlt : F.v < 4096 := by
  have b := F.b0
  have c := F.bc
  have d := F.cd
  have m := F.d50
  have a := F.c0
  refine lt_of_le_of_lt (b:=50*50) ?_ (by decide)
  unfold v
  gcongr <;> omega

instance curve : (E F.u F.v).IsElliptic := elliptic F.upos F.ult

lemma Tsing : (E F.u F.v).Nonsingular F.B ((F.b:ℚ)*F.c*F.d) := by
  rw [nonsing]
  unfold B u v
  push_cast
  ring

def T : (E F.u F.v).Point := .some _ _ F.Tsing

def x : ℚ := (F.B:ℚ) * ((F.w:ℚ)/F.r)^2
def y : ℚ := (F.b:ℚ)*F.c*F.d*((F.s:ℚ)/F.r)*((F.t:ℚ)/F.r)*((F.w:ℚ)/F.r)

lemma rn : (F.r:ℚ) ≠ 0 := by exact_mod_cast F.r0.ne'
lemma xp : 0 < F.x := by
  have b := F.Bpos
  have w := F.w0
  have r := F.r0
  unfold x
  positivity

lemma plus_u : F.x+F.u = (F.b:ℚ)*F.d*((F.t:ℚ)/F.r)^2 := by
  have a : F.b*F.c*F.w^2 + F.u*F.r^2 = F.b*F.d*F.t^2 := by
    rw [F.rd,F.rc]
    unfold u
    ring
  have m : (F.b:ℚ)*F.c*F.w^2+(F.u:ℚ)*F.r^2 = (F.b:ℚ)*F.d*F.t^2 := by exact_mod_cast a
  have := F.rn
  unfold x B
  push_cast
  field_simp
  linear_combination m

lemma plus_v : F.x+F.v = (F.c:ℚ)*F.d*((F.s:ℚ)/F.r)^2 := by
  have a : F.b*F.c*F.w^2 + F.v*F.r^2 = F.c*F.d*F.s^2 := by
    rw [F.rd,F.rb]
    unfold v
    ring
  have m : (F.b:ℚ)*F.c*F.w^2+(F.v:ℚ)*F.r^2 = (F.c:ℚ)*F.d*F.s^2 := by exact_mod_cast a
  have := F.rn
  unfold x B
  push_cast
  field_simp
  linear_combination m

lemma Psing : (E F.u F.v).Nonsingular F.x F.y := by
  rw [nonsing,F.plus_u,F.plus_v]
  unfold x B y
  push_cast
  ring

def P : (E F.u F.v).Point := .some _ _ F.Psing

lemma x_relation : (F.r:ℚ)^2 * F.x = (F.r:ℚ)^2*F.B + F.H*F.q := by
  have m : (F.w:ℚ)^2 = (F.r:ℚ)^2+(F.h:ℚ)*F.d*F.q := by exact_mod_cast F.rd
  have := F.rn
  unfold x B H
  push_cast
  field_simp
  linear_combination (F.b:ℚ)*F.c*m

lemma Tx : F.T.xRep = ![(F.B:ℚ),1] := rfl
lemma Px : F.P.xRep = ![F.x,1] := rfl

lemma different : F.P.xRep ≠ F.T.xRep := by
  intro e
  have h : F.x = (F.B:ℚ) := congrFun e 0
  have c := F.x_relation
  rw [h] at c
  have q : (F.q:ℚ) ≠ 0 := by exact_mod_cast F.nz
  have n : (F.H:ℚ) ≠ 0 := by exact_mod_cast F.Hpos.ne'
  exact mul_ne_zero n q (by linarith only [c])

lemma P_rep : Rep F.P (F.B*F.w^2) (F.r^2) := by
  refine ⟨(F.r:ℚ)^2,pow_ne_zero _ F.rn,?_,by rw [Px]; simp⟩
  rw [Px,Matrix.cons_val_zero]
  push_cast
  have := F.rn
  unfold x
  field_simp

end Quad
end RudinEC
