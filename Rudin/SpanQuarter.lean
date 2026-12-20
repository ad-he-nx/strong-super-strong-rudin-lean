/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.SpanVerified

@[expose] public section


/-!
For steps divisible by eight the roots may all be shifted down by
multiples of q/4. The value of the residue itself is allowed to
change. The root differences are even and primitivity is preserved.
-/
namespace Rudin.Span
open RudinABC
variable {n q a : ℕ} {v : ℕ → ℕ}

set_option maxHeartbeats 1200000 in
theorem quarter (r : Rival n q a v) (dv : 8 ∣ q) :
    ∃ (b : ℕ) (u : ℕ → ℕ), 0 < b ∧ 4*b < q ∧
      Rival n q ((b:ℤ)^2) u ∧ u n ≤ v n := by
  obtain ⟨c,rfl⟩ := dv
  have hq : (0:ℤ) < ↑(8*c) := by have := r.step; omega
  have hc : 0 < c := by omega
  let D := 2*c
  have eq : (↑(8*c):ℤ) = 4*(D:ℤ) := by unfold D; omega
  have hd : 0 < D := by unfold D; omega
  obtain ⟨x,hx,hr⟩ := r.roots hq
  have ha := hx 0 (Nat.zero_le _)
  rw [r.start,Nat.cast_zero,mul_zero,zero_add] at ha
  let b := x 0 % D
  let k := x 0 / D
  have hb : b < D := Nat.mod_lt _ hd
  have he : (b:ℤ) + (D:ℤ)*(k:ℤ) = x 0 := by exact_mod_cast Nat.mod_add_div (x 0) D
  have hcp : IsCoprime ((b:ℤ)^2) (D:ℤ) := by
    have h₁ : (a:ℤ) = (b:ℤ)^2 + (2*b*k+(D:ℤ)*k^2)*D := by rw [←ha,←he]; ring
    obtain ⟨s,t,ht⟩ := r.primitive
    rw [h₁,eq] at ht
    exact ⟨s,4*t+s*(2*b*k+(D:ℤ)*k^2),by linarith⟩
  have hc' : IsCoprime ((b:ℤ)^2) (↑(8*c):ℤ) := by
    apply (hcp.pow_right (n:=3)).of_isCoprime_of_dvd_right
    refine ⟨(c:ℤ)^2,?_⟩
    unfold D
    push_cast
    ring
  have hb' : 0 < b := by
    by_contra! h
    have hh := Int.isCoprime_iff_gcd_eq_one.mp hc'
    simp [show b = 0 by omega] at hh
    omega
  have odd (i : ℕ) (hi : i ≤ n) : x i % 2 = 1 := by
    have hs : (x i)^2 = 8*c*v i+a := by exact_mod_cast hx i hi
    have hz := one_mod r (by omega) hi
    rw [←hs] at hz
    by_contra fail
    obtain ⟨y,hy⟩ := (show 2 ∣ x i by omega)
    rw [hy,mul_pow,show (2:ℕ)^2=4 by decide] at hz
    omega
  let z (i : ℕ) := ((x i:ℤ)-x 0)/2
  have hz (i : ℕ) (hi : i ≤ n) : 2*z i = (x i:ℤ)-x 0 := by
    have hu := odd i hi
    have hv := odd 0 (by omega)
    unfold z
    omega
  let y (i : ℕ) : ℤ := x i - (D:ℤ)*k
  let w (i : ℕ) : ℤ := v i - (k:ℤ)*z i
  have hle (i : ℕ) (hi : i ≤ n) : x 0 ≤ x i := by
    rcases (Nat.zero_le i).eq_or_lt with h|h
    · rw [←h]
    · exact (hr 0 i h hi).le
  have hw (i : ℕ) (hi : i ≤ n) : (↑(8*c):ℤ)*w i + (b:ℤ)^2 = (y i)^2 := by
    have hh := hx i hi
    rw [eq] at hh ⊢
    unfold w y
    rw [show (b:ℤ) = (x 0:ℤ)-D*k by omega]
    linarith only [hh,ha,congrArg (fun t => (D:ℤ)*k*t) (hz i hi)]
  have hw₀ : w 0 = 0 := by simp [w,z,r.start]
  have hrise (i j : ℕ) (hij : i < j) (hj : j ≤ n) : w i < w j := by
    have hi := hij.le.trans hj
    have h₁ : y i < y j := by have := hr i j hij hj; unfold y; omega
    have h₂ : (y i)^2 < (y j)^2 :=
      pow_lt_pow_left₀ h₁ (by have := hle i hi; unfold y; omega) (by decide)
    rw [←hw i hi,←hw j hj] at h₂
    exact lt_of_mul_lt_mul_left (lt_of_add_lt_add_right h₂) hq.le
  have hn (i : ℕ) (hi : i ≤ n) : 0 ≤ w i := by
    by_cases h : i = 0
    · rw [h,hw₀]
    · have := hrise 0 i (by omega) hi; omega
  let u := fun i => (w i).toNat
  have hu : u n ≤ v n := by
    have hh : 0 ≤ (k:ℤ)*z n :=
      mul_nonneg (by positivity) (by have := hle n le_rfl; have := hz n le_rfl; omega)
    unfold u w
    omega
  refine ⟨b,u,hb',by omega,⟨⟨?_,?_,?_⟩,r.many,r.step,by positivity,hc',r.other,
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

end Rudin.Span
