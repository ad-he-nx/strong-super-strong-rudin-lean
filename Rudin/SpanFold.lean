/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.SpanDescent
public import Rudin.Twenty

@[expose] public section


/-! The even-step reduction preserves a weak span, exact primitivity,
and all selected hits. Only the original start and the step are needed. -/
namespace Rudin.Span
open RudinABC
variable {n q a : ℕ} {v : ℕ → ℕ}

theorem coprime (r : Rival n q a v) : q.Coprime a := by
  have h := Int.isCoprime_iff_gcd_eq_one.mp r.primitive.symm
  rwa [Int.gcd_natCast_natCast] at h

theorem step_floor (r : Rival n q a v) : 20001 ≤ q := by
  have h := r.over_twenty
  rw [Int.natAbs_natCast] at h
  omega

theorem odd_start (r : Rival n q a v) (even : 2 ∣ q) : Odd a :=
  Nat.coprime_two_left.mp ((coprime r).of_dvd_left even)

theorem one_mod (r : Rival n q a v) (even : 2 ∣ q) {i : ℕ} (hi : i ≤ n) :
    (q * v i + a) % 8 = 1 := by
  have ha := Nat.odd_iff.mp (odd_start r even)
  have he := dvd_mul_of_dvd_left even (v i)
  exact (square_residue (natural_hit r hi)).resolve_right (by omega)

theorem double_step (r : Rival n q a v) (even : 2 ∣ q) (ne : ¬8 ∣ q) :
    Rival n (↑(2*q):ℤ) a (fun i => v i / 2) := by
  have s (i : ℕ) (hi : i ≤ n) : 2 ∣ v i := by
    have h := one_mod r even hi
    have h₀ := one_mod r even (Nat.zero_le _)
    rw [r.start,mul_zero,zero_add] at h₀
    have hd : 8 ∣ q * v i := by omega
    by_contra ht
    have ho := Nat.coprime_two_left.mpr (Nat.odd_iff.mpr (show v i%2=1 by omega))
    exact ne ((show Nat.Coprime 8 (v i) from ho.pow_left 3).dvd_of_dvd_mul_right hd)
  have hq := step_floor r
  have hc : (2*q).Coprime a := Nat.coprime_mul_iff_left.mpr
    ⟨Nat.coprime_two_left.mpr (odd_start r even),coprime r⟩
  refine ⟨⟨by simp [r.start],?_,?_⟩,r.many,by omega,r.positive,?_,by omega,?_⟩
  · intro i j h hj
    have := r.rise i j h hj
    have := s i (by omega)
    have := s j hj
    omega
  · intro i hi
    rw [←Nat.cast_mul,mul_comm 2 q,mul_assoc,Nat.mul_div_cancel' (s _ hi),Nat.cast_mul]
    exact r.hit i hi
  · rw [Int.isCoprime_iff_gcd_eq_one,Int.gcd_natCast_natCast]
    exact hc.symm
  · exact (Nat.div_le_self _ _).trans r.short

theorem eight_step (r : Rival n q a v) (even : 2 ∣ q) :
    ∃ (Q : ℕ) (u : ℕ → ℕ), 8 ∣ Q ∧ Rival n Q a u := by
  by_cases e : 8 ∣ q
  · exact ⟨q,v,e,r⟩
  have r₁ := double_step r even e
  by_cases f : 8 ∣ 2*q
  · exact ⟨_,_,f,r₁⟩
  exact ⟨_,_,by show 8 ∣ 2*(2*q); omega,double_step r₁ (by omega) f⟩

/-- An arithmetic input from the small-length theorem. -/
def Base : Prop := ∀ n : ℕ, 4 ≤ n → n < 12 → Excluded n

def EvenRows : Prop := ∀ (n q a : ℕ) (v : ℕ → ℕ), 12 ≤ n →
    8 ∣ q → Rival n q a v → False

theorem descend (base : Base) (rows : EvenRows) : SpanLaw := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro h q a v r
    by_cases small : n < 12
    · exact base n h small r
    have hq : (q.natAbs:ℤ) = q := Int.natAbs_of_nonneg (by have := r.step; omega)
    have ha : (a.natAbs:ℤ) = a := Int.natAbs_of_nonneg (by have := r.positive; omega)
    have nr : Rival n q.natAbs a.natAbs v := by rwa [hq,ha]
    by_cases even : 2 ∣ q.natAbs
    · obtain ⟨s,u,es,t⟩ := eight_step nr even
      exact rows _ _ _ _ (by omega) es t
    exact no_odd nr (by omega) (fun k hk kn => ih k kn hk) (Nat.odd_iff.mpr (by omega))

end Rudin.Span
