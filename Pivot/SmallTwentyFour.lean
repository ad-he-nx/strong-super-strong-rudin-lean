module

public import Pivot.WindowParity

@[expose] public section

/-!
The mod-three split and compact profile analysis.
The compression and residue proofs adapt WindowClasses. Retaining the
full lower benchmark root 3h-2 permits one argument from K=13 upward.
Only the earlier-length hypothesis in Row is used for comparisons.
-/
set_option autoImplicit false
noncomputable section
namespace RudinWindow
open RudinsConjecture RudinsConjecture.ResidueBounds

private theorem root_budget {M h : ℕ} (count : h ≤ Q M 24 1) :
    (3*h-2)^2 ≤ 24*(M-1)+1 := by
  by_cases empty : h = 0
  · simp [empty]
  have lt := (benchmark_iff (Nat.pos_of_ne_zero empty)).mp count
  have root : 3*h-2 ≤ canonicalRoot (h-1) := by unfold canonicalRoot; omega
  have eqn : 24*t h+1 = canonicalRoot (h-1)^2 := value _
  calc
    _ ≤ canonicalRoot (h-1)^2 := Nat.pow_le_pow_left root 2
    _ = 24*t h+1 := eqn.symm
    _ ≤ _ := by omega

private theorem nine_square {z : ℕ} (hit : IsSquare z) (other : z%3 ≠ 1) :
    ∃ x : ℕ, z = 9*x^2 := by
  obtain ⟨y,hy⟩ := IsSquare.exists_sq _ hit
  have div : 3 ∣ y := by
    by_contra missing
    have choices : y%3 = 1 ∨ y%3 = 2 := by omega
    apply other
    rw [hy,sq,Nat.mul_mod]
    rcases choices with e|e <;> rw [e]
  obtain ⟨x,hx⟩ := div
  exact ⟨x,by rw [hy,hx]; ring⟩

private theorem thirds_impossible {K u z : ℕ} (many : 13 ≤ K) (total : u+z = K)
    (unit : 3*(3*u-2)^2 < 9*K^2) (zero : 9*(3*z-2)^2 < 9*K^2) : False := by
  have fewer : 3*z-2 < K := by
    by_contra! ge
    exact zero.not_ge (Nat.mul_le_mul_left 9 (Nat.pow_le_pow_left ge 2))
  have high : 7*K ≤ 4*(3*u-2) := by omega
  have bound := Nat.pow_le_pow_left high 2
  rw [mul_pow 7,mul_pow 4] at bound
  change 49*K^2 ≤ 16*(3*u-2)^2 at bound
  omega

namespace Row
variable {K N q a : ℕ} (r : Row K N q a)

include r

/-- The full quotient interval is padded through the largest possible
index. For 2 ≤ e ≤ 9, N ≥ 53 makes its length at least six and less
than N, even for a single occupied index. -/
private theorem compressed_root (I : Finset (Fin K)) {e c p b : ℕ}
    (low : 2 ≤ e) (high : e ≤ 9) (valid : IsNontrivial p b)
    (same : ∀ i ∈ I, r.n i % e = c)
    (hit : ∀ i ∈ I, IsSquare (p*(r.n i/e)+b)) :
    e*(3*I.card-2)^2 < 9*K^2 := by
  let M := (N-1)/e+1
  have base := r.above_base
  have ep : 0 < e := by omega
  have len : 6 ≤ M := by
    have h : 5 ≤ (N-1)/e := (Nat.le_div_iff_mul_le ep).mpr (by omega)
    omega
  have short : M < N := by
    have h := Nat.div_lt_self (show 0 < N-1 by omega) (show 1 < e by omega)
    omega
  have bound (i : Fin K) (_ : i ∈ I) : r.n i/e < M :=
    Nat.lt_succ_of_le (Nat.div_le_div_right (show r.n i ≤ N-1 by have := r.bound i; omega))
  have inj (i : Fin K) (hi : i ∈ I) (j : Fin K) (hj : j ∈ I)
      (eqn : r.n i/e = r.n j/e) : i = j := by
    apply r.mono.injective
    have x := Nat.mod_add_div (r.n i) e
    have y := Nat.mod_add_div (r.n j) e
    rw [same i hi,eqn] at x
    rw [same j hj] at y
    exact x.symm.trans y
  have card := count_image I _ bound hit inj
  have pay := root_budget (card.trans (r.smaller short len valid))
  rw [show M-1 = (N-1)/e from Nat.add_sub_cancel _ _] at pay
  have scaled := Nat.mul_le_mul_left e pay
  rw [mul_add,mul_one,mul_left_comm e 24] at scaled
  have div := Nat.mul_div_le (N-1) e
  have thin := r.width
  omega

/-- Unit squares all have value 1 modulo 3. Preserve the values and
multiply the step by 3 after taking the common index residue. -/
private theorem three_units (I : Finset (Fin K)) (missing : ¬ 3 ∣ q)
    (res : ∀ i ∈ I, (q*r.n i+a)%3 = 1) : 3*(3*I.card-2)^2 < 9*K^2 := by
  have many := r.many
  rcases I.eq_empty_or_nonempty with empty|⟨j,hj⟩
  · rw [empty,Finset.card_empty]
    have kp : 0 < K := by omega
    simpa using (show 0 < 9*K^2 by positivity)
  let c := r.n j % 3
  let b := q*c+a
  have cp : Nat.Coprime 3 q := Nat.prime_three.coprime_iff_not_dvd.mpr missing
  have same (i : Fin K) (hi : i ∈ I) : r.n i % 3 = c := by
    have sum : q*r.n i+a ≡ q*r.n j+a [MOD 3] := (res i hi).trans (res j hj).symm
    exact Nat.ModEq.cancel_left_of_coprime cp (Nat.ModEq.add_right_cancel' a sum)
  have valid : IsNontrivial (3*q) b := by
    have hq := r.good.1
    have hb : 1 ≤ b := r.good.2.1.trans (Nat.le_add_left _ _)
    have rem : b ≡ 1 [MOD 3] := by
      have eqn := reindex (same j hj) q a
      have e := res j hj
      rw [← eqn,mul_assoc 3,Nat.add_mod,Nat.mul_mod_right,zero_add,Nat.mod_mod] at e
      exact e
    have gcd : Nat.Coprime b 3 := rem.gcd_eq.trans (by decide)
    refine ⟨by omega,hb,Nat.coprime_mul_iff_left.mpr ⟨gcd.symm,?_⟩,?_⟩
    · exact (Nat.coprime_mul_left_add_right q a c).mpr r.good.2.2.1
    · intro eqn
      have e : 3*q = 1 := congrArg Prod.fst eqn
      omega
  refine compressed_root r I (by decide : 2 ≤ 3) (by decide) valid same ?_
  intro i hi
  unfold b
  rw [reindex (same i hi)]
  exact r.hit i

/-- All remaining values are nine times a square. Divide the values
and the index differences by nine, keeping the primitive step q. -/
private theorem three_zeros (I : Finset (Fin K)) (missing : ¬ 3 ∣ q)
    (res : ∀ i ∈ I, (q*r.n i+a)%3 ≠ 1) : 9*(3*I.card-2)^2 < 9*K^2 := by
  have many := r.many
  rcases I.eq_empty_or_nonempty with empty|⟨j,hj⟩
  · rw [empty,Finset.card_empty]
    have kp : 0 < K := by omega
    simpa using (show 0 < 9*K^2 by positivity)
  let c := r.n j % 9
  have cp : Nat.Coprime 9 q :=
    (Nat.prime_three.coprime_iff_not_dvd.mpr missing).pow_left 2
  have div (i : Fin K) (hi : i ∈ I) : 9 ∣ q*r.n i+a := by
    obtain ⟨x,hx⟩ := nine_square (r.hit i) (res i hi)
    exact ⟨x^2,hx⟩
  have same (i : Fin K) (hi : i ∈ I) : r.n i % 9 = c := by
    have sum : q*r.n i+a ≡ q*r.n j+a [MOD 9] :=
      (Nat.dvd_iff_mod_eq_zero.mp (div i hi)).trans
        (Nat.dvd_iff_mod_eq_zero.mp (div j hj)).symm
    exact Nat.ModEq.cancel_left_of_coprime cp (Nat.ModEq.add_right_cancel' a sum)
  have base : 9 ∣ q*c+a := by
    apply (Nat.dvd_add_iff_right (show 9 ∣ (9*q)*(r.n j/9) by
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
    intro eqn
    have e : q = 1 := congrArg Prod.fst eqn
    omega
  refine compressed_root r I (by decide : 2 ≤ 9) le_rfl valid same ?_
  intro i hi
  obtain ⟨x,hx⟩ := nine_square (r.hit i) (res i hi)
  rw [← reindex (same i hi) q a,hb,mul_assoc,← mul_add] at hx
  exact ⟨x,by simpa only [sq] using Nat.eq_of_mul_eq_mul_left (by decide : 0 < 9) hx⟩

theorem three : 3 ∣ q := by
  by_contra missing
  let P (i : Fin K) := (q*r.n i+a)%3 = 1
  have count := (Finset.univ : Finset (Fin K)).card_filter_add_card_filter_not P
  rw [Finset.card_univ,Fintype.card_fin] at count
  exact thirds_impossible r.many count
    (three_units r _ missing (fun _ hi => (Finset.mem_filter.mp hi).2))
    (three_zeros r _ missing (fun _ hi => (Finset.mem_filter.mp hi).2))

/-- A necessary condition under the first-failure hypotheses of Row.
It is not an arithmetic exclusion for arbitrary short packets. -/
theorem twentyfour : 24 ∣ q :=
  (by decide : Nat.Coprime 8 3).mul_dvd_of_dvd_of_dvd r.eight r.three

end Row
end RudinWindow
