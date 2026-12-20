/-
Adapted from Google DeepMind's formal-papers repository, PaperLib,
revision 6fbdced1be1cb1154052f19f5ca64052e32dc819.
Apache-2.0. See LICENSE-PaperLib.
Sources: PaperLib/NumberTheory/Diophantine/{NonnegLinear,SquaresProgression}.lean
Changes: selected the multiplicative factorization and four-square descent
only. Imports and module layout target Lean 4.34.1.
-/
/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Mathlib.NumberTheory.Divisors
public import Mathlib.Data.Set.Card
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section


set_option maxHeartbeats 3200000
/-! ### Four-variable multiplicative factorization -/

namespace Nat

/-- Four-variable multiplicative factorization over `ℕ`: `x * y = z * t` holds if and only if
there exist `u, v, w, r : ℕ` with `x = u * v`, `y = w * r`, `z = u * w`, and `t = v * r`. -/
theorem mul_eq_mul_iff_exists_mul {x y z t : ℕ} :
    x * y = z * t ↔ ∃ u v w r : ℕ, x = u * v ∧ y = w * r ∧ z = u * w ∧ t = v * r := by
  refine ⟨fun h ↦ ?_, by rintro ⟨u, v, w, r, rfl, rfl, rfl, rfl⟩; ring⟩
  rcases eq_or_ne x 0 with rfl | hx
  · simp only [zero_mul, eq_comm, mul_eq_zero] at h
    rcases h with rfl | rfl
    · exact ⟨0, t, y, 1, by ring, by ring, by ring, by ring⟩
    · exact ⟨z, 0, 1, y, by ring, by ring, by ring, by ring⟩
  · let u := Nat.gcd x z
    have hu_pos : 0 < u := Nat.gcd_pos_of_pos_left z (Nat.pos_of_ne_zero hx)
    have hx_eq : x = u * (x / u) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left x z)).symm
    have hz_eq : z = u * (z / u) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right x z)).symm
    have hv_pos : 0 < x / u := Nat.pos_of_ne_zero fun hv0 ↦ hx (by simpa [hv0] using hx_eq)
    have hvy_wt : (x / u) * y = (z / u) * t := Nat.eq_of_mul_eq_mul_left hu_pos <| by
      calc u * ((x / u) * y) = x * y := by rw [← mul_assoc, ← hx_eq]
        _ = z * t := h
        _ = u * ((z / u) * t) := by rw [← mul_assoc, ← hz_eq]
    have hv_dvd_t : (x / u) ∣ t :=
      (Nat.coprime_div_gcd_div_gcd hu_pos).dvd_of_dvd_mul_left ⟨y, hvy_wt.symm⟩
    have ht_eq : t = (x / u) * (t / (x / u)) := (Nat.mul_div_cancel' hv_dvd_t).symm
    have hy_eq : y = (z / u) * (t / (x / u)) :=
      Nat.eq_of_mul_eq_mul_left hv_pos <| by rw [hvy_wt]; nth_rw 1 [ht_eq]; ring
    exact ⟨u, x / u, z / u, t / (x / u), hx_eq, hy_eq, hz_eq, ht_eq⟩

end Nat
/-! ### Fermat–Euler theorem: no nontrivial four-term AP of squares -/

namespace Nat

private lemma dvd_three_of_sq_add_sq_mod_three {x y : ℕ} (h : (x ^ 2 + y ^ 2) % 3 = 0) :
    3 ∣ x ∧ 3 ∣ y := by
  have hx : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
  have hy : y % 3 = 0 ∨ y % 3 = 1 ∨ y % 3 = 2 := by omega
  have hmod : ((x % 3) ^ 2 + (y % 3) ^ 2) % 3 = 0 := by
    simpa [Nat.add_mod, Nat.pow_mod] using h
  rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;> simp [hx, hy] at hmod
  exact ⟨Nat.dvd_of_mod_eq_zero hx, Nat.dvd_of_mod_eq_zero hy⟩

private lemma coprime_mul_sub_sq {a b : ℕ} (hab : a.Coprime b) (hba : b < a) :
    (a * b).Coprime (a ^ 2 - b ^ 2) := by
  have hle : b ^ 2 ≤ a ^ 2 := Nat.pow_le_pow_left hba.le 2
  have heq : b ^ 2 + (a ^ 2 - b ^ 2) = a ^ 2 := Nat.add_sub_cancel' hle
  have h1 : a.Coprime (a ^ 2 - b ^ 2) := by
    refine Nat.coprime_of_dvd fun p hp hpa hpsub ↦ ?_
    have hpb2 : p ∣ b ^ 2 := (Nat.dvd_add_left hpsub).mp (heq.symm ▸ dvd_pow hpa (by decide))
    exact hp.not_dvd_one (hab.gcd_eq_one ▸ Nat.dvd_gcd hpa (hp.dvd_of_dvd_pow hpb2))
  have h2 : b.Coprime (a ^ 2 - b ^ 2) := by
    refine Nat.coprime_of_dvd fun p hp hpb hpsub ↦ ?_
    have hpa2 : p ∣ a ^ 2 := heq ▸ dvd_add (dvd_pow hpb (by decide)) hpsub
    exact hp.not_dvd_one (hab.gcd_eq_one ▸ Nat.dvd_gcd (hp.dvd_of_dvd_pow hpa2) hpb)
  exact h1.mul_left h2

private lemma four_ap_sq_descent_step
    {Q R S P z : ℕ}
    (ih : ∀ w' x' y' z' : ℕ, max w' z' < z →
      w' ^ 2 + y' ^ 2 = 2 * x' ^ 2 → x' ^ 2 + z' ^ 2 = 2 * y' ^ 2 → w' = x')
    (hR1 : 1 ≤ R) (hRQ : R < Q) (hP1 : 1 ≤ P) (hPS : P < S)
    (hcopPS : P.Coprime S)
    (hQR : Q ^ 2 - R ^ 2 = P * S) (hSP : S ^ 2 - P ^ 2 = 2 * Q * R)
    (hz : max S P < z) : False := by
  have hprod : (Q - R) * (Q + R) = P * S := by
    rw [mul_comm, ← Nat.sq_sub_sq, hQR]
  obtain ⟨a₁, b₁, c₁, d₁, ha₁b₁, hc₁d₁, ha₁c₁, hb₁d₁⟩ := Nat.mul_eq_mul_iff_exists_mul.mp hprod
  have ha₁ : 1 ≤ a₁ := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at ha₁c₁; omega
  have hb₁ : 1 ≤ b₁ := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hb₁d₁; omega
  have hc₁ : 1 ≤ c₁ := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at ha₁c₁; omega
  have hd₁ : 1 ≤ d₁ := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hb₁d₁; omega
  have hcop_prod : (a₁ * c₁).Coprime (b₁ * d₁) := by
    rw [← ha₁c₁, ← hb₁d₁]; exact hcopPS
  rw [Nat.coprime_mul_iff_left, Nat.coprime_mul_iff_right,
    Nat.coprime_mul_iff_right] at hcop_prod
  have ha₁d₁ : a₁.Coprime d₁ := hcop_prod.1.2
  have hb₁c₁ : b₁.Coprime c₁ := hcop_prod.2.1.symm
  have hrelZ : (b₁ : ℤ) ^ 2 * (2 * d₁ ^ 2 + a₁ ^ 2) = (c₁ : ℤ) ^ 2 * (d₁ ^ 2 + 2 * a₁ ^ 2) := by
    have h1Nat : Q = a₁ * b₁ + R := by omega
    have h1 : (Q : ℤ) - R = (a₁ : ℤ) * b₁ := by
      have h1Z : (Q : ℤ) = (a₁ : ℤ) * b₁ + R := by exact_mod_cast h1Nat
      linarith
    have h2 : (Q : ℤ) + R = (c₁ : ℤ) * d₁ := by exact_mod_cast hc₁d₁
    have h2Q : 2 * (Q : ℤ) = (c₁ : ℤ) * d₁ + a₁ * b₁ := by linarith
    have h2R : 2 * (R : ℤ) = (c₁ : ℤ) * d₁ - a₁ * b₁ := by linarith
    have hSPNat : S ^ 2 = 2 * Q * R + P ^ 2 := by
      have hle : P ^ 2 ≤ S ^ 2 := Nat.pow_le_pow_left hPS.le 2
      omega
    have hSPZ : (S : ℤ) ^ 2 - (P : ℤ) ^ 2 = 2 * (Q : ℤ) * R := by
      have hZ : (S : ℤ) ^ 2 = 2 * (Q : ℤ) * R + P ^ 2 := by exact_mod_cast hSPNat
      linarith
    have hPZ : (P : ℤ) = a₁ * c₁ := by exact_mod_cast ha₁c₁
    have hSZ : (S : ℤ) = b₁ * d₁ := by exact_mod_cast hb₁d₁
    have hdiff0 : (b₁ : ℤ) ^ 2 * (2 * d₁ ^ 2 + a₁ ^ 2) -
        (c₁ : ℤ) ^ 2 * (d₁ ^ 2 + 2 * a₁ ^ 2) = 0 := by
      calc (b₁ : ℤ) ^ 2 * (2 * d₁ ^ 2 + a₁ ^ 2) - (c₁ : ℤ) ^ 2 * (d₁ ^ 2 + 2 * a₁ ^ 2)
          = 2 * (((b₁ : ℤ) * d₁) ^ 2 - (a₁ * c₁) ^ 2) -
              ((c₁ * d₁ + a₁ * b₁) * (c₁ * d₁ - a₁ * b₁)) := by ring
        _ = 2 * ((S : ℤ) ^ 2 - (P : ℤ) ^ 2) - (2 * (Q : ℤ)) * (2 * (R : ℤ)) := by
            rw [← hSZ, ← hPZ, ← h2Q, ← h2R]
        _ = 0 := by linarith only [hSPZ]
    linarith only [hdiff0]
  have hrel : b₁ ^ 2 * (2 * d₁ ^ 2 + a₁ ^ 2) = c₁ ^ 2 * (d₁ ^ 2 + 2 * a₁ ^ 2) := by
    exact_mod_cast hrelZ
  let A := 2 * d₁ ^ 2 + a₁ ^ 2
  let B := d₁ ^ 2 + 2 * a₁ ^ 2
  let g₁ := A.gcd B
  have hA_pos : 0 < A := add_pos_of_nonneg_of_pos (Nat.zero_le _) (pow_pos ha₁ 2)
  have hg₁_pos : 0 < g₁ := Nat.gcd_pos_of_pos_left B hA_pos
  have hg₁_dvd_A : g₁ ∣ A := Nat.gcd_dvd_left A B
  have hg₁_dvd_B : g₁ ∣ B := Nat.gcd_dvd_right A B
  have hg₁_dvd_3d : g₁ ∣ 3 * d₁ ^ 2 := by
    have hsum : B + 3 * d₁ ^ 2 = 2 * A := by dsimp [A, B]; ring
    exact (Nat.dvd_add_right hg₁_dvd_B).mp (hsum ▸ dvd_mul_of_dvd_right hg₁_dvd_A 2)
  have hg₁_dvd_3a : g₁ ∣ 3 * a₁ ^ 2 := by
    have hsum : A + 3 * a₁ ^ 2 = 2 * B := by dsimp [A, B]; ring
    exact (Nat.dvd_add_right hg₁_dvd_A).mp (hsum ▸ dvd_mul_of_dvd_right hg₁_dvd_B 2)
  have hg₁_dvd_3 : g₁ ∣ 3 := by
    have h := Nat.dvd_gcd hg₁_dvd_3d hg₁_dvd_3a
    rwa [Nat.gcd_mul_left, (ha₁d₁.pow 2 2).symm.gcd_eq_one, mul_one] at h
  have hg₁_cases : g₁ = 1 ∨ g₁ = 3 := (Nat.dvd_prime Nat.prime_three).mp hg₁_dvd_3
  let u := A / g₁
  let v := B / g₁
  have hA_eq : A = g₁ * u := (Nat.mul_div_cancel' hg₁_dvd_A).symm
  have hB_eq : B = g₁ * v := (Nat.mul_div_cancel' hg₁_dvd_B).symm
  have huv_cop : u.Coprime v := Nat.coprime_div_gcd_div_gcd hg₁_pos
  have hrel_uv : b₁ ^ 2 * u = c₁ ^ 2 * v := Nat.eq_of_mul_eq_mul_left hg₁_pos <| by
    calc g₁ * (b₁ ^ 2 * u) = b₁ ^ 2 * (g₁ * u) := by ring
      _ = b₁ ^ 2 * A := by rw [← hA_eq]
      _ = c₁ ^ 2 * B := hrel
      _ = c₁ ^ 2 * (g₁ * v) := by rw [hB_eq]
      _ = g₁ * (c₁ ^ 2 * v) := by ring
  have hbc_cop : (b₁ ^ 2).Coprime (c₁ ^ 2) := hb₁c₁.pow 2 2
  have hu_dvd : u ∣ c₁ ^ 2 :=
    huv_cop.dvd_of_dvd_mul_right (by rw [← hrel_uv]; exact dvd_mul_left u (b₁ ^ 2))
  have hc_dvd_u : c₁ ^ 2 ∣ u :=
    hbc_cop.symm.dvd_of_dvd_mul_left ⟨v, hrel_uv⟩
  have hu_eq : u = c₁ ^ 2 := Nat.dvd_antisymm hu_dvd hc_dvd_u
  have hv_dvd : v ∣ b₁ ^ 2 :=
    huv_cop.symm.dvd_of_dvd_mul_right (by rw [hrel_uv]; exact dvd_mul_left v (c₁ ^ 2))
  have hb_dvd_v : b₁ ^ 2 ∣ v :=
    hbc_cop.dvd_of_dvd_mul_left ⟨u, hrel_uv.symm⟩
  have hv_eq : v = b₁ ^ 2 := Nat.dvd_antisymm hv_dvd hb_dvd_v
  rcases hg₁_cases with hg1 | hg3
  · have hA1 : 2 * d₁ ^ 2 + a₁ ^ 2 = c₁ ^ 2 := by simpa [A, u, hg1] using hu_eq
    have hB1 : d₁ ^ 2 + 2 * a₁ ^ 2 = b₁ ^ 2 := by simpa [B, v, hg1] using hv_eq
    have hmod : (b₁ ^ 2 + c₁ ^ 2) % 3 = 0 := by
      have hsum : b₁ ^ 2 + c₁ ^ 2 = 3 * (a₁ ^ 2 + d₁ ^ 2) := by linarith only [hA1, hB1]
      rw [hsum]; omega
    obtain ⟨hb3, hc3⟩ := dvd_three_of_sq_add_sq_mod_three hmod
    have h3 : (3 : ℕ) ∣ 1 := hb₁c₁.gcd_eq_one ▸ Nat.dvd_gcd hb3 hc3
    omega
  · have hA3 : 2 * d₁ ^ 2 + a₁ ^ 2 = 3 * c₁ ^ 2 := by
      calc 2 * d₁ ^ 2 + a₁ ^ 2 = A := rfl
        _ = g₁ * u := hA_eq
        _ = 3 * c₁ ^ 2 := by rw [hg3, hu_eq]
    have hB3 : d₁ ^ 2 + 2 * a₁ ^ 2 = 3 * b₁ ^ 2 := by
      calc d₁ ^ 2 + 2 * a₁ ^ 2 = B := rfl
        _ = g₁ * v := hB_eq
        _ = 3 * b₁ ^ 2 := by rw [hg3, hv_eq]
    have hap1 : a₁ ^ 2 + c₁ ^ 2 = 2 * b₁ ^ 2 := by linarith only [hA3, hB3]
    have hap2 : b₁ ^ 2 + d₁ ^ 2 = 2 * c₁ ^ 2 := by linarith only [hA3, hB3]
    have haP : a₁ ≤ P := by rw [ha₁c₁]; exact Nat.le_mul_of_pos_right a₁ hc₁
    have hdS : d₁ ≤ S := by rw [hb₁d₁]; exact Nat.le_mul_of_pos_left d₁ hb₁
    have hmax : max a₁ d₁ < z := lt_of_le_of_lt (max_le (le_trans haP (le_max_right S P))
      (le_trans hdS (le_max_left S P))) hz
    have ha₁b₁_eq : a₁ = b₁ := ih a₁ b₁ c₁ d₁ hmax hap1 hap2
    have hcb : c₁ = b₁ := by
      have hsq : c₁ ^ 2 = b₁ ^ 2 := by rw [ha₁b₁_eq] at hap1; linarith only [hap1]
      nlinarith only [hsq]
    have hdb : d₁ = b₁ := by
      have hsq : d₁ ^ 2 = b₁ ^ 2 := by rw [hcb] at hap2; linarith only [hap2]
      nlinarith only [hsq]
    have hQR_eq : Q - R = Q + R := by rw [ha₁b₁, hc₁d₁, ha₁b₁_eq, hcb, hdb]
    omega

private lemma coprime_of_sq_add_sq_eq_two_mul
    {u v m n : ℕ} (hu_odd : u % 2 = 1)
    (h1 : u ^ 2 + v ^ 2 = 2 * m ^ 2) (h2 : m ^ 2 + n ^ 2 = 2 * v ^ 2)
    (hprim : ∀ k : ℕ, k ∣ u → k ∣ m → k ∣ v → k ∣ n → k = 1) : u.Coprime v := by
  let k := u.gcd v
  have hku : k ∣ u := Nat.gcd_dvd_left u v
  have hkv : k ∣ v := Nat.gcd_dvd_right u v
  have hk_odd : k % 2 = 1 := by
    by_contra hne
    have hk2 : 2 ∣ k := Nat.dvd_of_mod_eq_zero (by omega)
    have hu2 : 2 ∣ u := dvd_trans hk2 hku
    omega
  have hk2_cop : (k ^ 2).Coprime 2 := by
    refine Nat.Coprime.pow_left 2 ?_
    rw [Nat.coprime_comm]
    exact Nat.prime_two.coprime_iff_not_dvd.mpr fun h2k ↦ by omega
  have hk2_2m : k ^ 2 ∣ 2 * m ^ 2 := by
    rw [← h1]
    exact dvd_add (pow_dvd_pow_of_dvd hku 2) (pow_dvd_pow_of_dvd hkv 2)
  have hkm : k ∣ m := (Nat.pow_dvd_pow_iff two_ne_zero).mp (hk2_cop.dvd_of_dvd_mul_left hk2_2m)
  have hkn : k ∣ n := (Nat.pow_dvd_pow_iff two_ne_zero).mp <| by
    have hdvd1 : k ^ 2 ∣ m ^ 2 := pow_dvd_pow_of_dvd hkm 2
    have hdvd2 : k ^ 2 ∣ 2 * v ^ 2 := dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hkv 2) 2
    exact (Nat.dvd_add_right hdvd1).mp (h2 ▸ hdvd2)
  exact hprim k hku hkm hkv hkn

private lemma not_four_ap_sq_lt
    {w x y z : ℕ} (hwx : w < x) (h₁ : w ^ 2 + y ^ 2 = 2 * x ^ 2)
    (h₂ : x ^ 2 + z ^ 2 = 2 * y ^ 2)
    (ih : ∀ w' x' y' z' : ℕ, max w' z' < z →
      w' ^ 2 + y' ^ 2 = 2 * x' ^ 2 → x' ^ 2 + z' ^ 2 = 2 * y' ^ 2 → w' = x') :
    False := by
  have hxy : x < y := by
    have hsq : x ^ 2 < y ^ 2 := by nlinarith only [hwx, h₁]
    nlinarith only [hsq]
  have hyz : y < z := by
    have hsq : y ^ 2 < z ^ 2 := by nlinarith only [hxy, h₂]
    nlinarith only [hsq]
  let g := Nat.gcd w (Nat.gcd x (Nat.gcd y z))
  have hgw : g ∣ w := Nat.gcd_dvd_left _ _
  have hgx : g ∣ x := dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
  have hgy : g ∣ y := dvd_trans (Nat.gcd_dvd_right _ _)
    (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _))
  have hgz : g ∣ z := dvd_trans (Nat.gcd_dvd_right _ _)
    (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _))
  have hz_pos : 0 < z := by omega
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right w
    (Nat.gcd_pos_of_pos_right x (Nat.gcd_pos_of_pos_right y hz_pos))
  have hg_eq_one : g = 1 := by
    by_contra hne
    have hg_gt : 1 < g := by omega
    let w₀ := w / g; let x₀ := x / g; let y₀ := y / g; let z₀ := z / g
    have hw_eq : w = g * w₀ := (Nat.mul_div_cancel' hgw).symm
    have hx_eq : x = g * x₀ := (Nat.mul_div_cancel' hgx).symm
    have hy_eq : y = g * y₀ := (Nat.mul_div_cancel' hgy).symm
    have hz_eq : z = g * z₀ := (Nat.mul_div_cancel' hgz).symm
    have hg2 : 0 < g ^ 2 := pow_pos hg_pos 2
    have h₁₀ : w₀ ^ 2 + y₀ ^ 2 = 2 * x₀ ^ 2 := Nat.eq_of_mul_eq_mul_left hg2 <| by
      calc g ^ 2 * (w₀ ^ 2 + y₀ ^ 2) = (g * w₀) ^ 2 + (g * y₀) ^ 2 := by ring
        _ = w ^ 2 + y ^ 2 := by rw [← hw_eq, ← hy_eq]
        _ = 2 * x ^ 2 := h₁
        _ = 2 * (g * x₀) ^ 2 := by rw [hx_eq]
        _ = g ^ 2 * (2 * x₀ ^ 2) := by ring
    have h₂₀ : x₀ ^ 2 + z₀ ^ 2 = 2 * y₀ ^ 2 := Nat.eq_of_mul_eq_mul_left hg2 <| by
      calc g ^ 2 * (x₀ ^ 2 + z₀ ^ 2) = (g * x₀) ^ 2 + (g * z₀) ^ 2 := by ring
        _ = x ^ 2 + z ^ 2 := by rw [← hx_eq, ← hz_eq]
        _ = 2 * y ^ 2 := h₂
        _ = 2 * (g * y₀) ^ 2 := by rw [hy_eq]
        _ = g ^ 2 * (2 * y₀ ^ 2) := by ring
    have hwz : w < z := by omega
    have hw₀z₀ : w₀ < z₀ := by nlinarith only [hw_eq, hz_eq, hwz, hg_pos]
    have hz₀_lt : max w₀ z₀ < z := by
      rw [max_eq_right hw₀z₀.le]
      exact Nat.div_lt_self hz_pos hg_gt
    have heq₀ : w₀ = x₀ := ih w₀ x₀ y₀ z₀ hz₀_lt h₁₀ h₂₀
    rw [heq₀] at hw_eq
    omega
  have sq_mod2 : ∀ t : ℕ, t ^ 2 % 2 = t % 2 := fun t ↦ by
    rcases Nat.mod_two_eq_zero_or_one t with h | h <;> simp [sq, Nat.mul_mod, h]
  have hwy_par : w % 2 = y % 2 := by
    have h2 : (w ^ 2 + y ^ 2) % 2 = 0 := by rw [h₁]; omega
    have hw2 := sq_mod2 w; have hy2 := sq_mod2 y; omega
  have hxz_par : x % 2 = z % 2 := by
    have h2 : (x ^ 2 + z ^ 2) % 2 = 0 := by rw [h₂]; omega
    have hx2 := sq_mod2 x; have hz2 := sq_mod2 z; omega
  have hw_odd : w % 2 = 1 := by
    by_contra hne
    have hw_even : w % 2 = 0 := by omega
    have hy_even : y % 2 = 0 := by omega
    obtain ⟨w₁, hw₁⟩ := Nat.dvd_of_mod_eq_zero hw_even
    obtain ⟨y₁, hy₁⟩ := Nat.dvd_of_mod_eq_zero hy_even
    have hx_even : x % 2 = 0 := by
      have : 2 * x ^ 2 = 4 * (w₁ ^ 2 + y₁ ^ 2) := by rw [← h₁, hw₁, hy₁]; ring
      have hx2_even : x ^ 2 % 2 = 0 := by omega
      rcases Nat.mod_two_eq_zero_or_one x with h | h
      · exact h
      · simp [sq, Nat.mul_mod, h] at hx2_even
    have hz_even : z % 2 = 0 := by omega
    have h2dvd : 2 ∣ g := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero hw_even)
      (Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero hx_even)
        (Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero hy_even) (Nat.dvd_of_mod_eq_zero hz_even)))
    rw [hg_eq_one] at h2dvd
    omega
  have hy_odd : y % 2 = 1 := by omega
  have hx_odd : x % 2 = 1 := by
    by_contra hne
    have hx_even : x % 2 = 0 := by omega
    obtain ⟨w₁, hw₁⟩ : ∃ w₁, w = 2 * w₁ + 1 := ⟨w / 2, by omega⟩
    obtain ⟨y₁, hy₁⟩ : ∃ y₁, y = 2 * y₁ + 1 := ⟨y / 2, by omega⟩
    obtain ⟨x₁, hx₁⟩ := Nat.dvd_of_mod_eq_zero hx_even
    have hmod4 : (2 * w₁ + 1) ^ 2 + (2 * y₁ + 1) ^ 2 = 2 * (2 * x₁) ^ 2 := by
      rw [← hw₁, ← hy₁, ← hx₁]; exact h₁
    have h4 : 4 * (w₁ ^ 2 + w₁ + y₁ ^ 2 + y₁) + 2 = 4 * (2 * x₁ ^ 2) := by linarith
    omega
  have hz_odd : z % 2 = 1 := by omega
  have hcop_wy : w.Coprime y :=
    coprime_of_sq_add_sq_eq_two_mul hw_odd h₁ h₂ fun k hkw hkx hky hkz ↦
      Nat.eq_one_of_dvd_one (hg_eq_one ▸ Nat.dvd_gcd hkw (Nat.dvd_gcd hkx (Nat.dvd_gcd hky hkz)))
  have hcop_xz : x.Coprime z :=
    (coprime_of_sq_add_sq_eq_two_mul hz_odd (by rw [add_comm]; exact h₂)
      (by rw [add_comm]; exact h₁) fun k hkz hky hkx hkw ↦
        Nat.eq_one_of_dvd_one
          (hg_eq_one ▸ Nat.dvd_gcd hkw (Nat.dvd_gcd hkx (Nat.dvd_gcd hky hkz)))).symm
  let a := (y - w) / 2
  let b := (y + w) / 2
  let c := (z - x) / 2
  let d := (z + x) / 2
  have ha_ge : 1 ≤ a := by omega
  have hb_ge : 1 ≤ b := by omega
  have hc_ge : 1 ≤ c := by omega
  have hd_ge : 1 ≤ d := by omega
  have hcop_ab : a.Coprime b := by
    have hdvd_y : a.gcd b ∣ y := by
      have heq : a + b = y := by omega
      exact heq ▸ dvd_add (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_right a b)
    have hdvd_w : a.gcd b ∣ w := by
      have heq : a + w = b := by omega
      exact (Nat.dvd_add_right (Nat.gcd_dvd_left a b)).mp (heq ▸ Nat.gcd_dvd_right a b)
    exact Nat.eq_one_of_dvd_one (hcop_wy.gcd_eq_one ▸ Nat.dvd_gcd hdvd_w hdvd_y)
  have hcop_cd : c.Coprime d := by
    have hdvd_z : c.gcd d ∣ z := by
      have heq : c + d = z := by omega
      exact heq ▸ dvd_add (Nat.gcd_dvd_left c d) (Nat.gcd_dvd_right c d)
    have hdvd_x : c.gcd d ∣ x := by
      have heq : c + x = d := by omega
      exact (Nat.dvd_add_right (Nat.gcd_dvd_left c d)).mp (heq ▸ Nat.gcd_dvd_right c d)
    exact Nat.eq_one_of_dvd_one (hcop_xz.gcd_eq_one ▸ Nat.dvd_gcd hdvd_x hdvd_z)
  have hab_cd : a * b = c * d := by
    have h2a_nat : 2 * a + w = y := by omega
    have h2a : 2 * (a : ℤ) = (y : ℤ) - w := by
      have h : 2 * (a : ℤ) + w = y := by exact_mod_cast h2a_nat
      linarith only [h]
    have h2b : 2 * (b : ℤ) = (y : ℤ) + w := by exact_mod_cast (by omega : 2 * b = y + w)
    have h2c_nat : 2 * c + x = z := by omega
    have h2c : 2 * (c : ℤ) = (z : ℤ) - x := by
      have h : 2 * (c : ℤ) + x = z := by exact_mod_cast h2c_nat
      linarith only [h]
    have h2d : 2 * (d : ℤ) = (z : ℤ) + x := by exact_mod_cast (by omega : 2 * d = z + x)
    have h₁Z : (w : ℤ) ^ 2 + (y : ℤ) ^ 2 = 2 * (x : ℤ) ^ 2 := by exact_mod_cast h₁
    have h₂Z : (x : ℤ) ^ 2 + (z : ℤ) ^ 2 = 2 * (y : ℤ) ^ 2 := by exact_mod_cast h₂
    have h4ab : 4 * (a : ℤ) * b = (y : ℤ) ^ 2 - w ^ 2 := by
      calc 4 * (a : ℤ) * b = (2 * a) * (2 * b) := by ring
        _ = ((y : ℤ) - w) * (y + w) := by rw [h2a, h2b]
        _ = (y : ℤ) ^ 2 - w ^ 2 := by ring
    have h4cd : 4 * (c : ℤ) * d = (z : ℤ) ^ 2 - x ^ 2 := by
      calc 4 * (c : ℤ) * d = (2 * c) * (2 * d) := by ring
        _ = ((z : ℤ) - x) * (z + x) := by rw [h2c, h2d]
        _ = (z : ℤ) ^ 2 - x ^ 2 := by ring
    have hZ : (a : ℤ) * b = (c : ℤ) * d := by linarith only [h4ab, h4cd, h₁Z, h₂Z]
    exact_mod_cast hZ
  obtain ⟨p, q, r, s, ha_eq, hb_eq, hc_eq, hd_eq⟩ := Nat.mul_eq_mul_iff_exists_mul.mp hab_cd
  have hp1 : 1 ≤ p := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at ha_eq; omega
  have hq1 : 1 ≤ q := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at ha_eq; omega
  have hr1 : 1 ≤ r := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hb_eq; omega
  have hs1 : 1 ≤ s := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hb_eq; omega
  have hab_cop : (p * q).Coprime (r * s) := by rw [← ha_eq, ← hb_eq]; exact hcop_ab
  have hcd_cop : (p * r).Coprime (q * s) := by rw [← hc_eq, ← hd_eq]; exact hcop_cd
  rw [Nat.coprime_mul_iff_left, Nat.coprime_mul_iff_right,
    Nat.coprime_mul_iff_right] at hab_cop hcd_cop
  have hpr : p.Coprime r := hab_cop.1.1
  have hps : p.Coprime s := hab_cop.1.2
  have hqr : q.Coprime r := hab_cop.2.1
  have hqs : q.Coprime s := hab_cop.2.2
  have hpq : p.Coprime q := hcd_cop.1.1
  have hrs : r.Coprime s := hcd_cop.2.2
  have hwZ : (w : ℤ) = (r : ℤ) * s - p * q := by
    have hnat : a + w = b := by omega
    have h : (a : ℤ) + w = b := by exact_mod_cast hnat
    have haZ : (a : ℤ) = p * q := by exact_mod_cast ha_eq
    have hbZ : (b : ℤ) = r * s := by exact_mod_cast hb_eq
    linarith only [h, haZ, hbZ]
  have hyZ : (y : ℤ) = (r : ℤ) * s + p * q := by
    have hnat : a + b = y := by omega
    have h : (a : ℤ) + b = y := by exact_mod_cast hnat
    have haZ : (a : ℤ) = p * q := by exact_mod_cast ha_eq
    have hbZ : (b : ℤ) = r * s := by exact_mod_cast hb_eq
    linarith only [h, haZ, hbZ]
  have hxZ : (x : ℤ) = (q : ℤ) * s - p * r := by
    have hnat : c + x = d := by omega
    have h : (c : ℤ) + x = d := by exact_mod_cast hnat
    have hcZ : (c : ℤ) = p * r := by exact_mod_cast hc_eq
    have hdZ : (d : ℤ) = q * s := by exact_mod_cast hd_eq
    linarith only [h, hcZ, hdZ]
  have hz_eq : z = q * s + p * r := by
    have : c + d = z := by omega
    omega
  have hrq : r < q := by
    have hprod_qr : ((q : ℤ) - r) * (s + p) = (x : ℤ) - w := by rw [hxZ, hwZ]; ring
    have hsp_pos : (0 : ℤ) < s + p := by positivity
    have hxw_pos : (0 : ℤ) < (x : ℤ) - w := by omega
    have hqr_pos : (0 : ℤ) < (q : ℤ) - r := by nlinarith only [hprod_qr, hsp_pos, hxw_pos]
    omega
  have hmainZ : ((q : ℤ) ^ 2 - (r : ℤ) ^ 2) * ((s : ℤ) ^ 2 - (p : ℤ) ^ 2) =
      2 * (p : ℤ) * q * r * s := by
    have h₁Z : (w : ℤ) ^ 2 + (y : ℤ) ^ 2 = 2 * (x : ℤ) ^ 2 := by exact_mod_cast h₁
    have h2mainZ : 2 * (((q : ℤ) ^ 2 - (r : ℤ) ^ 2) * ((s : ℤ) ^ 2 - (p : ℤ) ^ 2)) =
        2 * (2 * (p : ℤ) * q * r * s) := by
      calc 2 * (((q : ℤ) ^ 2 - (r : ℤ) ^ 2) * ((s : ℤ) ^ 2 - (p : ℤ) ^ 2))
          = 2 * (q * s - p * r) ^ 2 - (r * s - p * q) ^ 2 - (r * s + p * q) ^ 2 +
              4 * p * q * r * s := by ring
        _ = 2 * (x : ℤ) ^ 2 - (w : ℤ) ^ 2 - (y : ℤ) ^ 2 + 4 * p * q * r * s := by
            rw [← hxZ, ← hwZ, ← hyZ]
        _ = 2 * (2 * (p : ℤ) * q * r * s) := by linarith only [h₁Z]
    linarith only [h2mainZ]
  have hps_lt : p < s := by
    have hqr_pos : (0 : ℤ) < (q : ℤ) ^ 2 - (r : ℤ) ^ 2 := by nlinarith only [hrq]
    have hrhs_pos : (0 : ℤ) < 2 * (p : ℤ) * q * r * s := by positivity
    have hsp_pos : (0 : ℤ) < (s : ℤ) ^ 2 - (p : ℤ) ^ 2 := by
      nlinarith only [hmainZ, hqr_pos, hrhs_pos]
    nlinarith only [hsp_pos]
  have hmain : (q ^ 2 - r ^ 2) * (s ^ 2 - p ^ 2) = 2 * (q * r) * (p * s) := by
    have hqr_le : r ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left hrq.le 2
    have hps_le : p ^ 2 ≤ s ^ 2 := Nat.pow_le_pow_left hps_lt.le 2
    have h1 : (q : ℤ) ^ 2 - (r : ℤ) ^ 2 = ((q ^ 2 - r ^ 2 : ℕ) : ℤ) := by
      rw [Nat.cast_sub hqr_le]; push_cast; rfl
    have h2 : (s : ℤ) ^ 2 - (p : ℤ) ^ 2 = ((s ^ 2 - p ^ 2 : ℕ) : ℤ) := by
      rw [Nat.cast_sub hps_le]; push_cast; rfl
    have hZ : ((q ^ 2 - r ^ 2 : ℕ) : ℤ) * ((s ^ 2 - p ^ 2 : ℕ) : ℤ) =
        2 * ((q * r : ℕ) : ℤ) * ((p * s : ℕ) : ℤ) := by
      rw [← h1, ← h2]; push_cast; linarith only [hmainZ]
    exact_mod_cast hZ
  have hcop1 : (q * r).Coprime (q ^ 2 - r ^ 2) := coprime_mul_sub_sq hqr hrq
  have hcop2 : (p * s).Coprime (s ^ 2 - p ^ 2) :=
    mul_comm s p ▸ coprime_mul_sub_sq hps.symm hps_lt
  have hdvd_sp : q * r ∣ s ^ 2 - p ^ 2 := hcop1.dvd_of_dvd_mul_left <| by
    refine ⟨2 * (p * s), ?_⟩; rw [hmain]; ring
  have hdvd_qr : p * s ∣ q ^ 2 - r ^ 2 := hcop2.dvd_of_dvd_mul_right <| by
    refine ⟨2 * (q * r), ?_⟩; rw [hmain]; ring
  obtain ⟨m, hm⟩ := hdvd_qr
  obtain ⟨k, hk⟩ := hdvd_sp
  have hmk : m * k = 2 := by
    have hpos : 0 < (p * s) * (q * r) := by positivity
    refine Nat.eq_of_mul_eq_mul_right hpos ?_
    calc (m * k) * ((p * s) * (q * r)) = (p * s * m) * (q * r * k) := by ring
      _ = (q ^ 2 - r ^ 2) * (s ^ 2 - p ^ 2) := by rw [← hm, ← hk]
      _ = 2 * ((p * s) * (q * r)) := by rw [hmain]; ring
  have hsplit : (m = 1 ∧ k = 2) ∨ (m = 2 ∧ k = 1) := by
    rcases eq_or_ne m 1 with rfl | hm1
    · left; exact ⟨rfl, by omega⟩
    · have hm_ge : 2 ≤ m := by
        rcases eq_or_ne m 0 with rfl | hm0
        · simp at hmk
        · omega
      have hk1 : k ≤ 1 := by nlinarith only [hmk, hm_ge]
      have hk_ne0 : k ≠ 0 := fun h0 ↦ by simp [h0] at hmk
      have hk_eq : k = 1 := by omega
      right; exact ⟨by nlinarith only [hmk, hk_eq], hk_eq⟩
  have hmax_ps : max s p < z := by
    rw [hz_eq, max_lt_iff]
    exact ⟨by nlinarith only [hq1, hp1, hr1], by nlinarith only [hr1, hq1, hs1]⟩
  have hmax_qr : max q r < z := by
    rw [hz_eq, max_lt_iff]
    exact ⟨by nlinarith only [hs1, hp1, hr1], by nlinarith only [hp1, hq1, hs1]⟩
  rcases hsplit with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact four_ap_sq_descent_step ih hr1 hrq hp1 hps_lt hps
      (by simpa [mul_one] using hm) (by rw [hk]; ring) hmax_ps
  · exact four_ap_sq_descent_step ih hp1 hps_lt hr1 hrq hqr.symm
      (by rw [hk, mul_one, mul_comm]) (by rw [hm]; ring) hmax_qr

/-- **Fermat–Euler theorem over $\mathbb{N}$**: there is no nontrivial four-term arithmetic
progression of squares in $\mathbb{N}$. If $w^2 + y^2 = 2 x^2$ and $x^2 + z^2 = 2 y^2$, then
$w = x$. -/
theorem not_four_ap_sq {w x y z : ℕ} (h₁ : w ^ 2 + y ^ 2 = 2 * x ^ 2)
    (h₂ : x ^ 2 + z ^ 2 = 2 * y ^ 2) : w = x := by
  suffices h : ∀ M : ℕ, ∀ w x y z : ℕ, max w z ≤ M →
      w ^ 2 + y ^ 2 = 2 * x ^ 2 → x ^ 2 + z ^ 2 = 2 * y ^ 2 → w = x from
    h (max w z) w x y z le_rfl h₁ h₂
  intro M
  induction M using Nat.strong_induction_on with
  | _ M ih =>
    intro w' x' y' z' hmax h₁' h₂'
    by_contra hne
    have ih' : ∀ a b c d : ℕ, max a d < M →
        a ^ 2 + c ^ 2 = 2 * b ^ 2 → b ^ 2 + d ^ 2 = 2 * c ^ 2 → a = b :=
      fun a b c d hlt ↦ ih (max a d) hlt a b c d le_rfl
    rcases lt_or_gt_of_ne hne with hwx | hxw
    · have hxy : x' < y' := by
        have hsq : x' ^ 2 < y' ^ 2 := by nlinarith only [hwx, h₁']
        nlinarith only [hsq]
      have hyz : y' < z' := by
        have hsq : y' ^ 2 < z' ^ 2 := by nlinarith only [hxy, h₂']
        nlinarith only [hsq]
      have hz_le : z' ≤ M := (le_max_right w' z').trans hmax
      exact not_four_ap_sq_lt hwx h₁' h₂' fun a b c d hlt ↦ ih' a b c d (lt_of_lt_of_le hlt hz_le)
    · have hzy : z' < y' := by
        have hsq : z' ^ 2 < y' ^ 2 := by
          have hxy : y' ^ 2 < x' ^ 2 := by nlinarith only [hxw, h₁']
          nlinarith only [hxy, h₂']
        nlinarith only [hsq]
      have hyx : y' < x' := by
        have hsq : y' ^ 2 < x' ^ 2 := by nlinarith only [hxw, h₁']
        nlinarith only [hsq]
      have hw_le : w' ≤ M := (le_max_left w' z').trans hmax
      exact not_four_ap_sq_lt hzy (by rw [add_comm]; exact h₂') (by rw [add_comm]; exact h₁')
        fun a b c d hlt ↦ ih' a b c d (lt_of_lt_of_le hlt hw_le)

/-- Every four-term arithmetic progression of squares $w^2, x^2, y^2, z^2$ in $\mathbb{N}$ is
constant ($w = x = y = z$). -/
theorem four_ap_sq_all_eq {w x y z : ℕ} (h₁ : w ^ 2 + y ^ 2 = 2 * x ^ 2)
    (h₂ : x ^ 2 + z ^ 2 = 2 * y ^ 2) : w = x ∧ x = y ∧ y = z := by
  have hwx : w = x := not_four_ap_sq h₁ h₂
  have hxy : x = y := by
    have hsq : x ^ 2 = y ^ 2 := by rw [hwx] at h₁; omega
    nlinarith
  have hyz : y = z := by
    have hsq : y ^ 2 = z ^ 2 := by rw [hxy] at h₂; omega
    nlinarith
  exact ⟨hwx, hxy, hyz⟩

/-- Any four natural numbers that are squares and form a four-term arithmetic progression satisfy
$a = b$. -/
theorem not_four_ap_isSquare {a b c d : ℕ} (h₁ : a + c = 2 * b) (h₂ : b + d = 2 * c)
    (ha : IsSquare a) (hb : IsSquare b) (hc : IsSquare c) (hd : IsSquare d) : a = b := by
  rcases ha.exists_sq with ⟨w, rfl⟩
  rcases hb.exists_sq with ⟨x, rfl⟩
  rcases hc.exists_sq with ⟨y, rfl⟩
  rcases hd.exists_sq with ⟨z, rfl⟩
  rw [not_four_ap_sq h₁ h₂]

/-- Any four natural numbers that are squares and form a four-term arithmetic progression are all
equal ($a = b = c = d$). -/
theorem four_ap_isSquare_all_eq {a b c d : ℕ} (h₁ : a + c = 2 * b) (h₂ : b + d = 2 * c)
    (ha : IsSquare a) (hb : IsSquare b) (hc : IsSquare c) (hd : IsSquare d) :
    a = b ∧ b = c ∧ c = d := by
  have hab : a = b := not_four_ap_isSquare h₁ h₂ ha hb hc hd
  omega

end Nat

namespace Int

/-- **Fermat–Euler theorem over $\mathbb{Z}$**: if $w^2 + y^2 = 2 x^2$ and $x^2 + z^2 = 2 y^2$ in
$\mathbb{Z}$, then $w^2 = x^2$. -/
theorem not_four_ap_sq {w x y z : ℤ} (h₁ : w ^ 2 + y ^ 2 = 2 * x ^ 2)
    (h₂ : x ^ 2 + z ^ 2 = 2 * y ^ 2) : w ^ 2 = x ^ 2 := by
  have hw : (w.natAbs : ℤ) ^ 2 = w ^ 2 := Int.natAbs_sq w
  have hx : (x.natAbs : ℤ) ^ 2 = x ^ 2 := Int.natAbs_sq x
  have hy : (y.natAbs : ℤ) ^ 2 = y ^ 2 := Int.natAbs_sq y
  have hz : (z.natAbs : ℤ) ^ 2 = z ^ 2 := Int.natAbs_sq z
  have h₁' : w.natAbs ^ 2 + y.natAbs ^ 2 = 2 * x.natAbs ^ 2 := Int.natCast_inj.mp <| by
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [hw, hy, hx]; exact h₁
  have h₂' : x.natAbs ^ 2 + z.natAbs ^ 2 = 2 * y.natAbs ^ 2 := Int.natCast_inj.mp <| by
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [hx, hz, hy]; exact h₂
  have heq : w.natAbs = x.natAbs := Nat.not_four_ap_sq h₁' h₂'
  rw [← hw, ← hx, heq]

/-- Every four-term arithmetic progression of squares $w^2, x^2, y^2, z^2$ in $\mathbb{Z}$ has
constant square value ($w^2 = x^2 = y^2 = z^2$). -/
theorem four_ap_sq_all_eq {w x y z : ℤ} (h₁ : w ^ 2 + y ^ 2 = 2 * x ^ 2)
    (h₂ : x ^ 2 + z ^ 2 = 2 * y ^ 2) :
    w ^ 2 = x ^ 2 ∧ x ^ 2 = y ^ 2 ∧ y ^ 2 = z ^ 2 := by
  have hwx : w ^ 2 = x ^ 2 := not_four_ap_sq h₁ h₂
  omega

/-- **Fermat–Euler theorem for `IsSquare` over $\mathbb{Z}$**: any four squares $a, b, c, d \in
\mathbb{Z}$ forming an arithmetic progression satisfy $a = b$. -/
theorem not_four_ap_isSquare {a b c d : ℤ} (h₁ : a + c = 2 * b) (h₂ : b + d = 2 * c)
    (ha : IsSquare a) (hb : IsSquare b) (hc : IsSquare c) (hd : IsSquare d) : a = b := by
  rcases ha.exists_sq with ⟨w, rfl⟩
  rcases hb.exists_sq with ⟨x, rfl⟩
  rcases hc.exists_sq with ⟨y, rfl⟩
  rcases hd.exists_sq with ⟨z, rfl⟩
  exact not_four_ap_sq h₁ h₂

/-- Any four squares $a, b, c, d \in \mathbb{Z}$ forming an arithmetic progression are all equal
($a = b = c = d$). -/
theorem four_ap_isSquare_all_eq {a b c d : ℤ} (h₁ : a + c = 2 * b) (h₂ : b + d = 2 * c)
    (ha : IsSquare a) (hb : IsSquare b) (hc : IsSquare c) (hd : IsSquare d) :
    a = b ∧ b = c ∧ c = d := by
  have hab : a = b := not_four_ap_isSquare h₁ h₂ ha hb hc hd
  omega

end Int
