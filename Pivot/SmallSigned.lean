module

public import Pivot.SmallFactors
public import Mathlib.RingTheory.Int.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
From a nonzero square product of three integer numerators to the
finite list of possible Kummer signatures. This step uses no curve API.
-/
set_option autoImplicit false
namespace RudinEC

structure SignData where
  a : ℕ
  b : ℕ
  c : ℕ
  s : ℤ

namespace SignData

def u (d : SignData) : ℤ := d.s*d.a*d.b
def v (d : SignData) : ℤ := d.s*d.a*d.c
def w (d : SignData) : ℤ := (d.b:ℤ)*d.c

def eligible (d : SignData) (U V : ℤ) : Prop :=
  (d.s = 1 ∨ d.s = -1) ∧
  Squarefree d.a ∧ Squarefree d.b ∧ Squarefree d.c ∧
  d.a.Coprime d.b ∧ d.a.Coprime d.c ∧ d.b.Coprime d.c ∧
  (d.a:ℤ) ∣ U ∧ (d.b:ℤ) ∣ V ∧ (d.c:ℤ) ∣ V-U

def locally (d : SignData) (U V : ℤ) : Prop :=
  ∃ r s t w : ℤ, IsCoprime (d.u*r^2) (w^2) ∧
    d.u*r^2 + U*w^2 = d.v*s^2 ∧ d.u*r^2 + V*w^2 = d.w*t^2

variable {A B C U V Z : ℤ}

lemma signed_product (a : A ≠ 0) (b : B ≠ 0) (c : C ≠ 0)
    (l : A < B) (k : B < C) (sq : IsSquare (A*B*C)) :
    0 < C ∧ ∃ s : ℤ, (s=1 ∨ s= -1) ∧ A = s*(A.natAbs:ℤ) ∧ B = s*(B.natAbs:ℤ) := by
  have p : 0 < A*B*C := lt_of_le_of_ne sq.nonneg (mul_ne_zero (mul_ne_zero a b) c).symm
  have cp : 0 < C := by
    by_contra! hn
    have ab := mul_nonneg_of_nonpos_of_nonpos (l.trans_le (k.le.trans hn)).le (k.le.trans hn)
    exact (mul_nonpos_of_nonneg_of_nonpos ab hn).not_gt p
  refine ⟨cp,?_⟩
  rcases mul_pos_iff.mp (pos_of_mul_pos_left p cp.le) with h | h
  · exact ⟨1,Or.inl rfl,by omega,by omega⟩
  · exact ⟨-1,Or.inr rfl,by omega,by omega⟩

lemma shift_dvd {m d : ℤ} (prim : IsCoprime A Z) (p : m ∣ A)
    (q : m ∣ B) (diff : B-A=d*Z) : m ∣ d :=
  (prim.of_isCoprime_of_dvd_left p).dvd_of_dvd_mul_right
    (by rw [← diff]; exact dvd_sub q p)

theorem signed_factors (lt : 0 < U) (uv : U < V) (zp : 0 < Z)
    (a : A ≠ 0) (b : B ≠ 0) (c : C ≠ 0)
    (bu : B = A+U*Z) (cv : C = A+V*Z) (prim : IsCoprime A Z)
    (sq : IsSquare (A*B*C)) :
    ∃ d : SignData, d.eligible U V ∧ ∃ l m n : ℤ,
      A = d.u*l^2 ∧ B = d.v*m^2 ∧ C = d.w*n^2 := by
  have ab : A < B := by rw [bu]; exact lt_add_of_pos_right _ (mul_pos lt zp)
  have bc : B < C := by rw [bu,cv]; exact add_lt_add_right (mul_lt_mul_of_pos_right uv zp) _
  obtain ⟨p,s,sig,ha,hb⟩ := signed_product a b c ab bc sq
  have hc : C = (C.natAbs:ℤ) := by omega
  have sn : IsSquare (A.natAbs*B.natAbs*C.natAbs) := by
    obtain ⟨k,e⟩ := sq
    exact ⟨k.natAbs, by rw [← Int.natAbs_mul,← Int.natAbs_mul,e,Int.natAbs_mul]⟩
  obtain ⟨i,j,k,l,m,n,si,sj,sk,ij,ik,jk,ea,eb,ec⟩ :=
    three_factors (Int.natAbs_pos.mpr a) (Int.natAbs_pos.mpr b) (Int.natAbs_pos.mpr c) sn
  have a' : A = s*i*j*(l:ℤ)^2 := by rw [ha,ea]; push_cast; ring
  have b' : B = s*i*k*(m:ℤ)^2 := by rw [hb,eb]; push_cast; ring
  have c' : C = (j:ℤ)*k*(n:ℤ)^2 := by rw [hc,ec]; push_cast; ring
  refine ⟨⟨i,j,k,s⟩,⟨sig,si,sj,sk,ij,ik,jk,?_,?_,?_⟩,l,m,n,a',b',c'⟩
  · exact shift_dvd prim ⟨s*j*(l:ℤ)^2,by rw [a'];ring⟩
      (B:=B) ⟨s*k*(m:ℤ)^2,by rw [b'];ring⟩ (by rw [bu];ring)
  · exact shift_dvd prim ⟨s*i*(l:ℤ)^2,by rw [a'];ring⟩
      (B:=C) ⟨k*(n:ℤ)^2,by rw [c'];ring⟩ (by rw [cv];ring)
  · have pr : IsCoprime B Z := by rw [bu]; exact prim.add_mul_right_left U
    exact shift_dvd pr ⟨s*i*(m:ℤ)^2,by rw [b'];ring⟩
      (B:=C) ⟨j*(n:ℤ)^2,by rw [c'];ring⟩ (by rw [bu,cv];ring)

end SignData
end RudinEC
