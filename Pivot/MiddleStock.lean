module

public import Pivot.MiddleProjection

@[expose] public section

/-! Convert weight projection into natural-number certificate tests. -/
set_option autoImplicit false
noncomputable section
namespace RudinMiddle
open RudinShort RudinCompanion

def Floor (s j w : ℕ) : Prop :=
  ∀ R : ℕ, s ≤ R.primeFactors.card →
    ∃ V : Finset ℕ, V ⊆ R.primeFactors ∧ V.card=j ∧ Real.log (w:ℝ) ≤ ∑ p ∈ V, weight R p

theorem stock {s j w : ℕ} (A B : ℕ) (hb : 0<B) (hw : 0<w)
    (left : (slab 0 A).card+j ≤ s) (right : (slab A B).card=j)
    (product : w ≤ ∏ p ∈ slab A B, p) : Floor s j w := by
  intro R full
  have room : j+(slab 0 A).card ≤ R.primeFactors.card := by omega
  obtain ⟨V,sub,e,lo⟩ := outside room
  have p := replacement hb sub lo
  rw [e,right,sub_self,zero_mul,zero_add] at p
  exact ⟨V,sub,e,(Real.log_le_log (by positivity)
    (by exact_mod_cast product : (w:ℝ) ≤ ((∏ p ∈ slab A B, p:ℕ):ℝ))).trans p⟩

theorem power_log {j t s w z : ℕ} (small : s≤j*(t+1)) (wp : 0<w) (zp : 0<z)
    (test : z^(3*j*t) < 16^(j*t)*w^(3*(j*(t+1)-s))) :
    3*(j:ℝ)*t*Real.log (z:ℝ) < (j:ℝ)*t*Real.log 16 +
      3*((j:ℝ)*(t+1)-s)*Real.log (w:ℝ) := by
  have bound := Real.log_lt_log (by positivity : (0:ℝ)<(z:ℝ)^(3*j*t))
    (show (z:ℝ)^(3*j*t) < 16^(j*t)*(w:ℝ)^(3*(j*(t+1)-s)) by exact_mod_cast test)
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,Real.log_pow,
    Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub small,
    Nat.cast_mul,Nat.cast_add,Nat.cast_one] at bound
  norm_num only [Nat.cast_ofNat] at bound
  exact bound

theorem Project.power {R j t w z s a : ℕ} {X : ℝ}
    (proj : Project R j t X) (pos : 0<X) (floor : Floor a j w)
    (lo : a ≤ R.primeFactors.card) (hi : R.primeFactors.card ≤ s)
    (jp : 0<j) (tp : 0<t) (wp : 0<w) (zp : 0<z)
    (small : s≤j*(t+1)) (test : z^(3*j*t) < 16^(j*t)*w^(3*(j*(t+1)-s))) :
    (z:ℝ)<X := by
  obtain ⟨P,top,avg,cost⟩ := proj
  obtain ⟨V,sub,size,price⟩ := floor R lo
  have f := price.trans (top V sub size)
  have p : 0≤P := (Real.log_nonneg (by exact_mod_cast wp : (1:ℝ)≤w)).trans f
  have h : (R.primeFactors.card:ℝ) ≤ s := by exact_mod_cast hi
  have gap : (s:ℝ)≤(j:ℝ)*(t+1) := by exact_mod_cast small
  have goal := power_log small wp zp test
  apply (Real.log_lt_log_iff (by positivity) pos).mp
  apply lt_of_mul_lt_mul_left _ (by positivity : (0:ℝ) ≤ 3*j*t)
  linarith only [goal,avg,mul_le_mul_of_nonneg_right h p,
    mul_le_mul_of_nonneg_left cost (Nat.cast_nonneg (α:=ℝ) j),
    mul_le_mul_of_nonneg_left f (sub_nonneg.mpr gap)]

theorem Project.capped {R j w z a C : ℕ} {X : ℝ}
    (proj : Project R j 3 X) (pos : 0<X) (floor : Floor a j w)
    (lo : a ≤ R.primeFactors.card) (cap : Real.log (R:ℝ) ≤ Real.log (C:ℝ))
    (cp : 0<C) (wp : 0<w) (zp : 0<z) (test : C*z^3 < 16*w^4) :
    (z:ℝ)<X := by
  obtain ⟨P,top,_,cost⟩ := proj
  obtain ⟨V,sub,size,price⟩ := floor R lo
  have f := price.trans (top V sub size)
  have b := Real.log_lt_log (by positivity : (0:ℝ)<(C:ℝ)*(z:ℝ)^3)
    (show (C:ℝ)*(z:ℝ)^3 < 16*(w:ℝ)^4 by exact_mod_cast test)
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by norm_num) (by positivity),
    Real.log_pow, Real.log_pow] at b
  norm_num only [Nat.cast_ofNat] at b cost
  apply (Real.log_lt_log_iff (by positivity) pos).mp
  linarith only [b,f,cap,cost]

end RudinMiddle
