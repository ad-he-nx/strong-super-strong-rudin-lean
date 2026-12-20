module

public import Pivot.MiddleStock
public import Pivot.MiddleShortPeriod

@[expose] public section

/-! Power tests on intervals of support counts. One lower endpoint
supplies each floor. The upper endpoint is used in the exponent. -/
set_option autoImplicit false
noncomputable section
namespace RudinMiddle
open RudinShort RudinCompanion RudinWindow

def Column (j t z a b : ℕ) : Prop :=
  ∀ (R : ℕ) (X : ℝ), Project R j t X → 0<X →
    a≤R.primeFactors.card → R.primeFactors.card≤b → (z:ℝ)<X

theorem segment {j t z a b : ℕ} (A B w : ℕ)
    (cert : 0<B ∧ 0<w ∧ 0<j ∧ 0<t ∧ 0<z ∧
      (slab 0 A).card+j ≤ a ∧ (slab A B).card=j ∧ w ≤ (∏ p ∈ slab A B, p) ∧
      b≤j*(t+1) ∧ z^(3*j*t) < 16^(j*t)*w^(3*(j*(t+1)-b))) :
    Column j t z a b := by
  obtain ⟨hb,hw,hj,ht,hz,left,right,product,small,test⟩ := cert
  intro R X p pos low high
  exact p.power pos (stock A B hb hw left right product) low high hj ht hw hz small test

theorem stitch {j t z a b c : ℕ} (left : Column j t z a b)
    (right : Column j t z (b+1) c) : Column j t z a c := by
  intro R X p pos low high
  by_cases h : R.primeFactors.card≤b
  · exact left R X p pos low h
  · exact right R X p pos (by omega) high

theorem limited {R j z s C : ℕ} {X : ℝ} (A B w : ℕ)
    (p : Project R j 3 X) (pos : 0<X) (low : s≤R.primeFactors.card)
    (cap : Real.log (R:ℝ) ≤ Real.log (C:ℝ))
    (cert : 0<B ∧ 0<w ∧ 0<C ∧ 0<z ∧
      (slab 0 A).card+j ≤ s ∧ (slab A B).card=j ∧ w ≤ (∏ p ∈ slab A B, p) ∧
      C*z^3 < 16*w^4) : (z:ℝ)<X := by
  obtain ⟨hb,hw,hc,hz,left,right,product,test⟩ := cert
  exact p.capped pos (stock A B hb hw left right product) low cap hc hw hz test

namespace Marks
variable {K R a : ℕ} (r : Marks K R a)

theorem conflict {M u v : ℕ} (hi : K≤M) (l : (u:ℝ)<r.L) (h : (v:ℝ)<r.H)
    (bad : (3*M^2+8*u)^2 < 64*u*v) : False := by
  have c := r.couple (Nat.cast_nonneg u) l.le h.le
  have t : (K:ℝ) ≤ M := by exact_mod_cast hi
  have no : (3*(M:ℝ)^2+8*u)^2 < 64*(u:ℝ)*v := by exact_mod_cast bad
  have bd : Y K+u ≤ (3*(M:ℝ)^2+8*u)/8 := by
    unfold Y
    linarith only [pow_le_pow_left₀ (Nat.cast_nonneg _) t 2]
  linarith only [c,no,pow_le_pow_left₀ (by unfold Y; positivity) bd 2]

include r
theorem row {j t u v m n M : ℕ} (left : Column j t u m n)
    (right : Column (j+1) t v m n) (hi : K≤M)
    (lo : m≤R.primeFactors.card) (up : R.primeFactors.card≤n)
    (space : j+1≤5) (odd : Odd t) (many : 3≤t) (room : 2^j*(t-1)<K)
    (bad : (3*M^2+8*u)^2 < 64*u*v) : False := by
  have count := r.five
  have p := r.positive_project (j:=j) (by omega) odd many room
  have q := r.paired_project (j:=j+1) (by omega) (by omega) odd many (by simpa using room)
  exact r.conflict hi (left R _ p r.L_pos lo up) (right R _ q r.H_pos lo up) bad

end Marks
end RudinMiddle
