/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Spacing

@[expose] public section


/-! Translate all selected roots by the same multiple of the modulus.
Congruences persist and the span can only decrease. -/
namespace Rudin
open RudinABC
variable {n : ℕ} {a q : ℤ} {v : ℕ → ℕ}

set_option maxHeartbeats 850000 in
theorem Rival.reduce_root (r : Rival n q a v) :
    ∃ (b : ℕ) (u : ℕ → ℕ), 0 < b ∧ b < q.natAbs ∧
      Rival n q ((b:ℤ)^2) u ∧ u n ≤ v n := by
  have hq : 0 < q := by have := r.step; omega
  have hq' := Int.natAbs_pos.mpr hq.ne'
  obtain ⟨x,hx,hr⟩ := r.roots hq
  have ha := hx 0 (Nat.zero_le _)
  rw [r.start,Nat.cast_zero,mul_zero,zero_add] at ha
  let b := x 0 % q.natAbs
  let k := x 0 / q.natAbs
  have hb : b < q.natAbs := Nat.mod_lt _ hq'
  have he : (b:ℤ) + q*(k:ℤ) = x 0 := by
    have := Nat.mod_add_div (x 0) q.natAbs
    have hh : (b:ℤ) + (q.natAbs:ℤ)*(k:ℤ) = x 0 := by exact_mod_cast this
    rwa [Int.natAbs_of_nonneg hq.le] at hh
  have hc : IsCoprime ((b:ℤ)^2) q := by
    have h₁ : a = (b:ℤ)^2 + (2*b*k+q*k^2)*q := by rw [←ha,←he]; ring
    obtain ⟨s,t,ht⟩ := r.primitive
    rw [h₁] at ht
    exact ⟨s,t+s*(2*b*k+q*k^2),by linarith⟩
  have hb' : 0 < b := by
    by_contra! h
    have hh := Int.isCoprime_iff_gcd_eq_one.mp hc
    simp [show b = 0 by omega] at hh
    have := r.step
    omega
  let y (i : ℕ) : ℤ := x i - q*(k:ℤ)
  let w (i : ℕ) : ℤ := v i - 2*(k:ℤ)*((x i:ℤ)-x 0)
  have hy₀ : y 0 = b := by unfold y; omega
  have hle (i : ℕ) (hi : i ≤ n) : x 0 ≤ x i := by
    by_cases h : i = 0
    · rw [h]
    · exact (hr 0 i (by omega) hi).le
  have ypos (i : ℕ) (hi : i ≤ n) : (b:ℤ) ≤ y i := by
    have := hle i hi
    unfold y
    omega
  have hw (i : ℕ) (hi : i ≤ n) : q*w i + (b:ℤ)^2 = (y i)^2 := by
    unfold w y
    rw [show (b:ℤ) = (x 0:ℤ)-q*k by omega]
    linarith only [hx i hi,ha]
  have hw₀ : w 0 = 0 := by simp [w,r.start]
  have hrise (i j : ℕ) (hij : i < j) (hj : j ≤ n) : w i < w j := by
    have hi := hij.le.trans hj
    have h₁ : y i < y j := by have := hr i j hij hj; unfold y; omega
    have h₂ : (y i)^2 < (y j)^2 :=
      pow_lt_pow_left₀ h₁ (by have := ypos i hi; omega) (by decide)
    rw [←hw i hi,←hw j hj] at h₂
    exact lt_of_mul_lt_mul_left (lt_of_add_lt_add_right h₂) hq.le
  have hn (i : ℕ) (hi : i ≤ n) : 0 ≤ w i := by
    by_cases he : i = 0
    · rw [he,hw₀]
    · have := hrise 0 i (by omega) hi; omega
  let u := fun i => (w i).toNat
  have hu : u n ≤ v n := by
    have hh : 0 ≤ 2*(k:ℤ)*((x n:ℤ)-x 0) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr (by exact_mod_cast hle n le_rfl))
    unfold u w
    omega
  refine ⟨b,u,hb',hb,⟨⟨?_,?_,?_⟩,r.many,r.step,by positivity,hc,r.other,
    hu.trans r.short⟩,hu⟩
  · simp [u,hw₀]
  · intro i j hij hj
    have := hrise i j hij hj
    have := hn i (hij.le.trans hj)
    unfold u
    omega
  · intro i hi
    refine ⟨y i,?_⟩
    rw [show (u i:ℤ) = w i by exact Int.toNat_of_nonneg (hn i hi),hw i hi,sq]

end Rudin
