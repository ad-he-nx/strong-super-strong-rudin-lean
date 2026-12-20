module

public import Pivot.WindowMinimal

@[expose] public section

/-!
Each class is counted in a progression padded through the maximum possible
quotient index. Since N ≥ 53 these comparison lengths are at least six.
-/
set_option autoImplicit false
noncomputable section
namespace RudinWindow
open RudinsConjecture

theorem reindex {n c e : ℕ} (same : n % e = c) (q a : ℕ) :
    (e*q)*(n/e)+(q*c+a) = q*n+a := by
  have rep := Nat.mod_add_div n e
  rw [same] at rep
  rw [← add_assoc, mul_comm e q,mul_assoc q e,← mul_add,add_comm (e*(n/e)),rep]

theorem unit_square {x : ℕ} (odd : ¬ 2 ∣ x) : x^2 % 8 = 1 := by
  have choices : x % 8 = 1 ∨ x % 8 = 3 ∨ x % 8 = 5 ∨ x % 8 = 7 := by omega
  rw [sq,Nat.mul_mod]
  rcases choices with e|e|e|e <;> rw [e]

theorem four_square {z : ℕ} (hit : IsSquare z) (other : z % 8 ≠ 1) :
    ∃ x : ℕ, z = 4*x^2 := by
  obtain ⟨y,hy⟩ := IsSquare.exists_sq _ hit
  have even : 2 ∣ y := by
    by_contra odd
    exact other (by rw [hy]; exact unit_square odd)
  obtain ⟨x,hx⟩ := even
  exact ⟨x,by rw [hy,hx]; ring⟩

namespace Row
variable {K N q a : ℕ} (r : Row K N q a)

include r

theorem compress (I : Finset (Fin K)) {e c p b : ℕ}
    (low : 2 ≤ e) (high : e ≤ 8) (valid : IsNontrivial p b)
    (same : ∀ i ∈ I, r.n i % e = c)
    (hit : ∀ i ∈ I, IsSquare (p*(r.n i/e)+b)) :
    e * (I.card-1)^2 < K^2 := by
  let M := (N-1)/e+1
  have base := r.above_base
  have positive : 0 < e := by omega
  have len : 6 ≤ M := by
    have h : 5 ≤ (N-1)/e := (Nat.le_div_iff_mul_le positive).mpr (by omega)
    omega
  have short : M < N := by
    have h := Nat.div_lt_self (show 0 < N-1 by omega) (show 1 < e by omega)
    omega
  have bound (i : Fin K) (_ : i ∈ I) : r.n i / e < M :=
    Nat.lt_succ_of_le (Nat.div_le_div_right (show r.n i ≤ N-1 by have := r.bound i; omega))
  have inj (i : Fin K) (hi : i ∈ I) (j : Fin K) (hj : j ∈ I)
      (eqn : r.n i / e = r.n j / e) : i = j := by
    apply r.mono.injective
    have x := Nat.mod_add_div (r.n i) e
    have y := Nat.mod_add_div (r.n j) e
    rw [same i hi,eqn] at x
    rw [same j hj] at y
    exact x.symm.trans y
  have card := count_image I _ bound hit inj
  have pay := benchmark_width (card.trans (r.smaller short len valid))
  rw [show M-1 = (N-1)/e from Nat.add_sub_cancel _ _] at pay
  nlinarith only [Nat.mul_le_mul_left e pay, Nat.mul_div_le (N-1) e, r.width, Nat.sub_le N 1]

theorem odd_class (I : Finset (Fin K)) (odd : ¬ 2 ∣ q)
    (res : ∀ i ∈ I, (q*r.n i+a) % 8 = 1) : 8 * (I.card-1)^2 < K^2 := by
  have many := r.many
  rcases I.eq_empty_or_nonempty with empty|⟨j,hj⟩
  · rw [empty,Finset.card_empty]
    have kpos : 0 < K := by omega
    simpa using (show 0 < K^2 by positivity)
  let c := r.n j % 8
  let b := q*c+a
  have cp : Nat.Coprime 8 q :=
    (Nat.coprime_pow_left_iff (by decide : 0<3) 2 q).mpr
      (Nat.prime_two.coprime_iff_not_dvd.mpr odd)
  have same (i : Fin K) (hi : i ∈ I) : r.n i % 8 = c := by
    have sum : q*r.n i+a ≡ q*r.n j+a [MOD 8] := (res i hi).trans (res j hj).symm
    exact Nat.ModEq.cancel_left_of_coprime cp (Nat.ModEq.add_right_cancel' a sum)
  have valid : IsNontrivial (8*q) b := by
    have hq := r.good.1
    have hb : 1 ≤ b := r.good.2.1.trans (Nat.le_add_left _ _)
    have rem : b ≡ 1 [MOD 8] := by
      have eqn := reindex (same j hj) q a
      have t := res j hj
      rw [← eqn, mul_assoc 8, Nat.add_mod, Nat.mul_mod_right,zero_add,Nat.mod_mod] at t
      exact t
    have gcd : Nat.Coprime b 8 := rem.gcd_eq.trans (by decide)
    refine ⟨by omega,hb,Nat.coprime_mul_iff_left.mpr ⟨gcd.symm,?_⟩,?_⟩
    · exact (Nat.coprime_mul_left_add_right q a c).mpr r.good.2.2.1
    · intro eqn
      have e : 8*q=1 := congrArg Prod.fst eqn
      omega
  refine r.compress I (by decide : 2 ≤ 8) le_rfl valid same ?_
  intro i hi
  unfold b
  rw [reindex (same i hi)]
  exact r.hit i

theorem even_class (I : Finset (Fin K)) (odd : ¬ 2 ∣ q)
    (res : ∀ i ∈ I, (q*r.n i+a) % 8 ≠ 1) : 4 * (I.card-1)^2 < K^2 := by
  have many := r.many
  rcases I.eq_empty_or_nonempty with empty|⟨j,hj⟩
  · rw [empty,Finset.card_empty]
    have kpos : 0 < K := by omega
    simpa using (show 0 < K^2 by positivity)
  let c := r.n j % 4
  have cp : Nat.Coprime 4 q :=
    (Nat.coprime_pow_left_iff (by decide : 0<2) 2 q).mpr
      (Nat.prime_two.coprime_iff_not_dvd.mpr odd)
  have div (i : Fin K) (hi : i ∈ I) : 4 ∣ q*r.n i+a := by
    obtain ⟨x,hx⟩ := four_square (r.hit i) (res i hi)
    exact ⟨x^2,hx⟩
  have same (i : Fin K) (hi : i ∈ I) : r.n i % 4 = c := by
    have sum : q*r.n i+a ≡ q*r.n j+a [MOD 4] :=
      (Nat.dvd_iff_mod_eq_zero.mp (div i hi)).trans
        (Nat.dvd_iff_mod_eq_zero.mp (div j hj)).symm
    exact Nat.ModEq.cancel_left_of_coprime cp (Nat.ModEq.add_right_cancel' a sum)
  have base : 4 ∣ q*c+a := by
    apply (Nat.dvd_add_iff_right (show 4 ∣ (4*q)*(r.n j/4) by
      rw [mul_assoc]; exact dvd_mul_right _ _)).mpr
    rw [reindex (same j hj)]
    exact div j hj
  obtain ⟨b,hb⟩ := base
  have valid : IsNontrivial q b := by
    have hq := r.step
    have ha := r.good.2.1
    have prime := (Nat.coprime_mul_left_add_right q a c).mpr r.good.2.2.1
    rw [hb] at prime
    refine ⟨by omega,by omega,(Nat.coprime_mul_iff_right.mp prime).2,?_⟩
    intro e
    have h : q=1 := congrArg Prod.fst e
    omega
  refine r.compress I (by decide : 2 ≤ 4) (by decide) valid same ?_
  intro i hi
  obtain ⟨x,hx⟩ := four_square (r.hit i) (res i hi)
  rw [← reindex (same i hi) q a,hb,mul_assoc,← mul_add] at hx
  exact ⟨x, by simpa only [sq] using Nat.eq_of_mul_eq_mul_left (by decide : 0<4) hx⟩

end Row
end RudinWindow
