/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.FewFactors
public import Rudin.LocalSigns

@[expose] public section


namespace Rudin.Opposite
open RudinABC Signs

/-- Write q=δ²Q with δ either one or two. The root offsets u
satisfy u²+Au=Qv with A twice the first root divided by δ. -/
structure Scale (n : ℕ) (q a : ℤ) (v : ℕ → ℕ) (δ Q A : ℕ)
    (x u : ℕ → ℕ) : Prop where
  base : Base q δ Q
  lead : 0 < A
  twice : δ*A = 2*x 0
  start : u 0 = 0
  rise : ∀ i j, i < j → j ≤ n → u i < u j
  root : ∀ i, i ≤ n → (x i:ℤ)^2 = q*(v i:ℤ)+a
  off : ∀ i, i ≤ n → x i = x 0 + δ*u i
  eq : ∀ i, i ≤ n → (u i)^2 + A*u i = Q*v i

variable {n : ℕ} {a q : ℤ} {v x u : ℕ → ℕ} {δ Q A : ℕ}

theorem scale (r : Rival n q a v) :
    ∃ δ Q A x u, Scale n q a v δ Q A x u := by
  have hq : 0 < q := by have := r.step; omega
  obtain ⟨δ,Q,b⟩ := base hq
  obtain ⟨x,hx,hr⟩ := r.roots hq
  have h₀ := hx 0 (Nat.zero_le _)
  rw [r.start,Nat.cast_zero,mul_zero,zero_add] at h₀
  have hx₀ : 0 < x 0 := by
    by_contra! h
    rw [show x 0 = 0 by omega] at h₀
    have := r.positive
    norm_num at h₀
    omega
  have hd : δ ∣ 2 := by rcases b.scale with h|h <;> simp [h]
  obtain ⟨A,hA⟩ := dvd_mul_of_dvd_left hd (x 0)
  have hA' : 0 < A := Nat.pos_of_ne_zero fun he => by rw [he,mul_zero] at hA; omega
  let u := fun i => (x i-x 0)/δ
  have hoff (i : ℕ) (hi : i ≤ n) : x i = x 0+δ*u i := by
    have hl : x 0 ≤ x i := by
      by_cases h : i = 0
      · rw [h]
      · exact (hr 0 i (by omega) hi).le
    have he := (b.two (x:=(x i:ℤ)) (r:=(x 0:ℤ))
      (show q ∣ (x i:ℤ)^2-(x 0:ℤ)^2 from ⟨v i, by rw [hx i hi,h₀]; ring⟩)).1
    rw [←Nat.cast_sub hl] at he
    have hh := Nat.mul_div_cancel' (Int.natCast_dvd_natCast.mp he)
    unfold u
    omega
  refine ⟨δ,Q,A,x,u,b,hA',hA.symm,by simp [u],?_,hx,hoff,?_⟩
  · intro i j hij hj
    have h := hr i j hij hj
    rw [hoff i (hij.le.trans hj),hoff j hj] at h
    exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_add_lt_add_left h)
  · intro i hi
    have he : x i ^ 2 = δ^2*Q*v i + x 0 ^ 2 := by
      have hh := hx i hi
      rw [←h₀,b.eq] at hh
      exact_mod_cast hh
    rw [hoff i hi] at he
    have hδ := b.dpos
    apply Nat.eq_of_mul_eq_mul_left (show 0 < δ^2 by positivity)
    linarith only [he,congrArg (fun z => z*(δ*u i)) hA]

theorem Scale.le (s : Scale n q a v δ Q A x u) (i : ℕ) (hi : i ≤ n) : u i ≤ u n := by
  rcases hi.eq_or_lt with he|hl
  · rw [he]
  · exact (s.rise i n hl le_rfl).le

theorem Scale.bounds (s : Scale n q a v δ Q A x u) (r : Rival n q a v) :
    27 ≤ Q ∧ Q ≠ 54 := by
  have hq := r.step
  have h₁ := column_min (by omega : 0 < q.natAbs) r.three_columns
  have he := s.base.eq
  rcases s.base.scale with h|h <;> rw [h] at he <;> norm_num at he
  · omega
  · refine ⟨by omega,?_⟩
    intro hQ
    have ht := r.three_columns
    rw [show q.natAbs = 216 by omega] at ht
    have hc : columns 216 = 2 := by
      unfold columns
      rw [show 216 = 2^3*3^3 by decide,Nat.primeFactors_mul (by decide) (by decide),
        Nat.primeFactors_pow _ (by decide),Nat.primeFactors_pow _ (by decide),
        Nat.prime_two.primeFactors,Nat.prime_three.primeFactors]
      decide
    omega

end Rudin.Opposite
