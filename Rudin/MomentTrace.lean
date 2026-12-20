/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.PrimeMoment

@[expose] public section


namespace Rudin
open Finset Real Signs

namespace Signs
variable {I P : Finset ℕ} {w : ℕ → ℝ} {u : Bits} {L c U : ℝ}

theorem Bounds.square_relaxed (h : Bounds I P w u L c U) (hi : 1 < (I.card:ℝ)) :
    ((I.card:ℝ)-1)*(∑ p ∈ P, w p^2) ≤ L^2+((I.card:ℝ)-1)*U^2 := by
  have hf := h.square.resolve_right (by intro he; norm_num [he] at hi)
  apply le_of_mul_le_mul_left _ (by linarith : 0 < (I.card:ℝ))
  linarith only [mul_le_mul_of_nonneg_left hf (sub_nonneg.mpr hi.le),
    sq_nonneg (((I.card:ℝ)-1)*(c-U)-L),mul_nonneg (sub_nonneg.mpr hi.le) (sq_nonneg U)]

private theorem quadratic (m X V : ℝ) (hm : 288 ≤ m) (hx : 824 ≤ X)
    (hv : V^2 ≤ 11.3^2) (he : m*(7.55*X-1835) ≤ X^2+m*V^2) :
    7.55*m-302 < X := by
  by_contra! h
  linarith only [he,hm,hx,h,mul_le_mul_of_nonneg_left hv (by linarith : 0 ≤ m),
    mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr h)]

end Signs

variable {n : ℕ} {a q : ℤ} {v : ℕ → ℕ}

theorem Rival.moment_square (r : Rival n q a v) :
    ∃ Q : ℕ, 0 < Q ∧ Q ≤ q.natAbs ∧ q.natAbs ≤ 4*Q ∧
      (n:ℝ)*(7.55*log (Q:ℝ) - 1835) ≤ log (Q:ℝ)^2 + (n:ℝ)*log (2*v n:ℝ)^2 := by
  obtain ⟨Q,u,c,hq,h₀,h₁,_,hu,hp⟩ := r.signsystem
  have hn := r.many
  have he : Bounds (range (n+1)) Q.primeFactors (wt Q) u (log (Q:ℝ)) c (log (2*v n:ℝ)) :=
    ⟨wt_nonneg,wt_sum hq,hu,fun i hi j hj h => (hp i hi j hj h).2.1,
      fun i hi j hj h => (hp i hi j hj h).2.2⟩
  have hh := he.square_relaxed (by rw [card_range];exact_mod_cast (show 1 < n+1 by omega))
  rw [card_range,Nat.cast_add,Nat.cast_one,add_sub_cancel_right] at hh
  exact ⟨Q,hq,h₀,h₁,(mul_le_mul_of_nonneg_left (prime_moment hq)
    (Nat.cast_nonneg n)).trans hh⟩

theorem Rival.moment_lower (r : Rival n q a v) (hn : 288 ≤ n) (hu : n < 313) :
    7.55*(n:ℝ) - 302 < log (q.natAbs:ℝ) := by
  obtain ⟨Q,hQ,h₀,h₁,he⟩ := r.moment_square
  have hq : 0 < q.natAbs := by have := r.step; omega
  have h₂ := log_le_log (by positivity : 0 < (q.natAbs:ℝ))
    (by exact_mod_cast h₁ : (q.natAbs:ℝ) ≤ 4*Q)
  rw [log_mul (by norm_num) (by positivity),show (4:ℝ) = 2^2 by norm_num,log_pow] at h₂
  norm_num only [Nat.cast_ofNat] at h₂
  have hx : 824 ≤ log (Q:ℝ) := by
    linarith only [h₂,r.mid_log (by omega) hu,log_two_lt_d9]
  have hv : 0 < v n := by have := r.rise 0 n (by omega) le_rfl; omega
  have hv' := r.short.trans (pos_strict.monotone (by omega : n ≤ 312))
  rw [show pos 312 = 36582 by decide] at hv'
  have hb : log (2*v n:ℝ) ≤ 11.3 := by
    have hc := log_cap (n:=73164) (a:=163) (b:=10) (x:=11.3)
      (by decide) (by decide) (by decide +kernel) (by norm_num)
    exact (log_le_log (by positivity : 0 < (2*v n:ℝ)) (by
      exact_mod_cast (by omega : 2*v n ≤ 73164) : (2*v n:ℝ) ≤ (73164:ℕ))).trans hc
  have hl := log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2*v n) : (1:ℝ) ≤ 2*v n)
  exact (Signs.quadratic _ _ _ (by exact_mod_cast hn) hx
    (pow_le_pow_left₀ hl hb 2) he).trans_le
    (log_le_log (by positivity) (by exact_mod_cast h₀))

end Rudin
