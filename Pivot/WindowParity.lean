module

public import Pivot.WindowClasses

@[expose] public section

/-!
Odd step would force incompatible counts in the two root classes.
A primitive even step with valuation one or two would force all marks
into one parity. The two elementary congruence lemmas come from PT1.
-/
set_option autoImplicit false
noncomputable section
namespace RudinWindow
open RudinsConjecture

/-- With even primitive step every square value is one modulo eight. -/
theorem odd_square {q a i : ℕ} (cop : q.Coprime a) (even : 2 ∣ q)
    (hit : IsSquare (q*i+a)) : (q*i+a) % 8 = 1 := by
  obtain ⟨x,hx⟩ := hit
  have odd : ¬ 2 ∣ x := by
    intro d
    have hval : 2 ∣ q*i+a := by
      rw [hx]
      exact dvd_mul_of_dvd_left d x
    have da : 2 ∣ a := (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left even i)).mpr hval
    have g : 2 ∣ Nat.gcd q a := Nat.dvd_gcd even da
    rw [show Nat.gcd q a = 1 from cop] at g
    exact (by decide : ¬ 2 ∣ (1:ℕ)) g
  have choices : x % 8 = 1 ∨ x % 8 = 3 ∨ x % 8 = 5 ∨ x % 8 = 7 := by omega
  rw [hx, Nat.mul_mod]
  rcases choices with e|e|e|e <;> rw [e]

theorem same_parity {q a i j : ℕ} (cop : q.Coprime a) (even : 2 ∣ q)
    (short : ¬ 8 ∣ q) (hi : IsSquare (q*i+a)) (hj : IsSquare (q*j+a)) :
    i%2 = j%2 := by
  have same : q*i+a ≡ q*j+a [MOD 8] :=
    (odd_square cop even hi).trans (odd_square cop even hj).symm
  have c := Nat.ModEq.add_right_cancel' a same
  change (q*i)%8 = (q*j)%8 at c
  rw [Nat.mul_mod q i, Nat.mul_mod q j] at c
  have choices : q%8 = 2 ∨ q%8 = 4 ∨ q%8 = 6 := by omega
  rcases choices with e|e|e <;> rw [e] at c <;> omega

theorem margin {K : ℕ} (many : 13 ≤ K) : K^2 ≤ 2*(K-3)^2 := by
  obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le many
  rw [show 13+z-3 = 10+z by omega]
  nlinarith only [Nat.zero_le z,Nat.zero_le (z^2)]

theorem partition {K o e : ℕ} (many : 13 ≤ K) (both : o+e=K)
    (odd : 8*(o-1)^2 < K^2) (even : 4*(e-1)^2 < K^2) : False := by
  have few : 2*(e-1) < K := by
    by_contra! ge
    nlinarith only [even,Nat.pow_le_pow_left ge 2]
  have h : K-3 ≤ 2*(o-1) := by omega
  nlinarith only [odd,Nat.pow_le_pow_left h 2,margin many]

namespace Row
variable {K N q a : ℕ} (r : Row K N q a)

include r
theorem even : 2 ∣ q := by
  by_contra odd
  let P (i : Fin K) := (q*r.n i+a)%8=1
  have cnt := (Finset.univ : Finset (Fin K)).card_filter_add_card_filter_not P
  rw [Finset.card_univ,Fintype.card_fin] at cnt
  exact partition r.many cnt
    (r.odd_class _ odd (fun _ hi => (Finset.mem_filter.mp hi).2))
    (r.even_class _ odd (fun _ hi => (Finset.mem_filter.mp hi).2))


theorem eight : 8 ∣ q := by
  by_contra short
  have same (i : Fin K) (_ : i ∈ Finset.univ) : r.n i % 2 = 0 := by
    simpa [r.first] using same_parity r.good.2.2.1 r.even short (r.hit i) (r.hit r.lo)
  have valid : IsNontrivial (2*q) a := by
    have hq := r.good.1
    have cop := r.good.2.2.1
    refine ⟨by omega,r.good.2.1,Nat.coprime_mul_iff_left.mpr
      ⟨Nat.Coprime.of_dvd_left r.even cop,cop⟩,?_⟩
    intro e
    have one : 2*q=1 := congrArg Prod.fst e
    omega
  have hits (i : Fin K) (hi : i ∈ Finset.univ) : IsSquare ((2*q)*(r.n i/2)+a) := by
    have eqn := reindex (same i hi) q a
    simp only [mul_zero,zero_add] at eqn
    rw [eqn]
    exact r.hit i
  have pay := r.compress Finset.univ (by decide : 2≤2) (by decide) valid same hits
  rw [Finset.card_univ,Fintype.card_fin] at pay
  nlinarith only [pay,margin r.many,Nat.pow_le_pow_left (show K-3≤K-1 by omega) 2]

end Row

theorem odd_hits {K q a : ℕ} {n : Fin K → ℕ} (cop : q.Coprime a) (even : 2 ∣ q)
    (hit : ∀ i, IsSquare (q*n i+a)) : OddHits q a n := by
  intro i
  obtain ⟨x,hx⟩ := IsSquare.exists_sq _ (hit i)
  have rem := odd_square cop even (hit i)
  rw [hx] at rem
  have odd : ¬ 2 ∣ x := by
    intro d
    have dv : 2 ∣ x^2 := dvd_pow d (by decide)
    omega
  have h := Nat.coprime_two_left.mp (Nat.prime_two.coprime_iff_not_dvd.mpr odd)
  exact ⟨x,by omega,h,hx⟩

end RudinWindow
