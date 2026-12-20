module

public import Pivot.SmallSigned
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Int.ModEq

@[expose] public section

/-!
A two-chart local obstruction. Normalize by w at a unit denominator,
and by r when p divides w. In the second chart w² vanishes modulo p²
and takes just two values modulo eight at two. No square-root routine
over a finite field is needed.
-/
set_option autoImplicit false

namespace RudinEC.SignData
variable {d : SignData} {u v w x y U V m : ℤ} {p : ℕ}

/-- A square residue in the specified class up to a possibly nonunit factor. -/
def matchSq (m c x : ℤ) : Prop := ∃ r : ℤ, x ≡ c*r^2 [ZMOD m]

def affine (d : SignData) (m U V : ℤ) : Prop :=
  ∃ a : ℤ, matchSq m d.u a ∧ matchSq m d.v (a+U) ∧ matchSq m d.w (a+V)

def vertical (d : SignData) (m h U V : ℤ) : Prop :=
  matchSq m d.v (d.u+U*h) ∧ matchSq m d.w (d.u+V*h)

lemma inverse (k : ℕ) (pr : p.Prime) (h : ¬(p:ℤ) ∣ x) :
    ∃ a : ℤ, a*x ≡ 1 [ZMOD (p:ℤ)^k] := by
  have t : IsCoprime x p := Int.isCoprime_iff_nat_coprime.mpr (by
    rw [Int.natAbs_natCast,Nat.coprime_comm,pr.coprime_iff_not_dvd,← Int.natCast_dvd]
    exact h)
  obtain ⟨a,b,e⟩ := (t.pow_right : IsCoprime x ((p:ℤ)^k))
  refine ⟨a,Int.modEq_iff_dvd.mpr ⟨b,?_⟩⟩
  exact (sub_eq_of_eq_add' e.symm).trans (mul_comm ..)

lemma affine_chart {r s a : ℤ} (inv : a*w ≡ 1 [ZMOD m])
    (e : u*r^2+U*w^2=v*s^2) : matchSq m v (u*(a*r)^2+U) := by
  refine ⟨a*s,?_⟩
  have h := (inv.symm.pow 2).mul_left U
  rw [one_pow,mul_one] at h
  apply (h.add_left (u*(a*r)^2)).trans
  rw [show u*(a*r)^2+U*(a*w)^2=(u*r^2+U*w^2)*a^2 by ring,e]
  rw [show v*s^2*a^2=v*(a*s)^2 by ring]

lemma vertical_chart {r s a h : ℤ} (inv : a*r ≡ 1 [ZMOD m])
    (sq : (a*w)^2 ≡ h [ZMOD m]) (e : u*r^2+U*w^2=v*s^2) :
    matchSq m v (u+U*h) := by
  refine ⟨a*s,?_⟩
  have g := (inv.symm.pow 2).mul_left u
  rw [one_pow,mul_one] at g
  apply (g.add (sq.symm.mul_left U)).trans
  rw [show u*(a*r)^2+U*(a*w)^2=(u*r^2+U*w^2)*a^2 by ring,e,
    show v*s^2*a^2=v*(a*s)^2 by ring]

lemma split_local (pr : p.Prime) (loc : d.locally U V) (k : ℕ) :
    d.affine ((p:ℤ)^k) U V ∨
    (¬ (p:ℤ) ∣ d.u) ∧
    ∀ j : ℕ, ∃ b : ℤ, (p:ℤ) ∣ b ∧
      ∀ h : ℤ, b^2 ≡ h [ZMOD (p:ℤ)^j] → d.vertical ((p:ℤ)^j) h U V := by
  obtain ⟨r,s,t,w,prim,e,f⟩ := loc
  by_cases dw : (p:ℤ) ∣ w
  · have nn : ¬ (p:ℤ) ∣ d.u*r^2 :=
      fun g => (Nat.prime_iff_prime_int.mp pr).not_unit
        (prim.isUnit_of_dvd' g (dvd_pow dw (by decide : 2 ≠ 0)))
    have nr : ¬ (p:ℤ) ∣ r := fun h =>
      nn (dvd_mul_of_dvd_right (dvd_pow h (by decide : 2 ≠ 0)) _)
    refine Or.inr ⟨fun g => nn (dvd_mul_of_dvd_left g _),?_⟩
    intro j
    obtain ⟨a,ha⟩ := inverse j pr nr
    exact ⟨a*w,dvd_mul_of_dvd_right dw a,fun _ sq =>
      ⟨vertical_chart ha sq e,vertical_chart ha sq f⟩⟩
  obtain ⟨a,ha⟩ := inverse k pr dw
  exact Or.inl ⟨_,⟨a*r,Int.ModEq.rfl⟩,affine_chart ha e,affine_chart ha f⟩

theorem prime_chart (pr : p.Prime) (loc : d.locally U V) :
    d.affine ((p:ℤ)^2) U V ∨
    (¬ (p:ℤ) ∣ d.u) ∧ d.vertical ((p:ℤ)^2) 0 U V := by
  rcases split_local pr loc 2 with h|⟨nn,g⟩
  · exact Or.inl h
  obtain ⟨b,e,f⟩ := g 2
  exact Or.inr ⟨nn,f 0 (pow_dvd_pow_of_dvd e 2).modEq_zero_int⟩

lemma dyadic_cases (h : (2:ℤ) ∣ x) : x^2 ≡ 0 [ZMOD 8] ∨ x^2 ≡ 4 [ZMOD 8] := by
  have z : x%8=0 ∨ x%8=2 ∨ x%8=4 ∨ x%8=6 := by omega
  have e := (Int.mod_modEq x 8).symm.pow 2
  rcases z with z|z|z|z <;> rw [z] at e
  · exact Or.inl (e.trans (by decide))
  · exact Or.inr (e.trans (by decide))
  · exact Or.inl (e.trans (by decide))
  · exact Or.inr (e.trans (by decide))

theorem dyadic_chart (loc : d.locally U V) :
    d.affine 128 U V ∨ (¬ (2:ℤ) ∣ d.u) ∧
      (d.vertical 8 0 U V ∨ d.vertical 8 4 U V) := by
  rcases split_local Nat.prime_two loc 7 with h|⟨nn,g⟩
  · exact Or.inl h
  obtain ⟨b,e,f⟩ := g 3
  exact Or.inr ⟨nn,(dyadic_cases e).imp (f 0) (f 4)⟩

end RudinEC.SignData
