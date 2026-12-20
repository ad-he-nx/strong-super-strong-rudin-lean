/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.LocalSigns
public import Rudin.Gram

@[expose] public section


namespace Rudin.Signs
open Finset Real
noncomputable section

def wt (Q p : ℕ) := log (pp Q p:ℝ)
def modProduct (δ Q : ℕ) (T : Finset ℕ) : ℤ := δ * ∏ p ∈ T, (pp Q p:ℤ)

variable {δ Q : ℕ} {q : ℤ} {T : Finset ℕ}

theorem pp_pos {p : ℕ} (h : p ∈ Q.primeFactors) : 0 < pp Q p :=
  Nat.pow_pos (Nat.pos_of_mem_primeFactors h)

theorem wt_nonneg (p : ℕ) (h : p ∈ Q.primeFactors) : 0 ≤ wt Q p :=
  log_nonneg (by exact_mod_cast (show 1 ≤ pp Q p from pp_pos h))

theorem wt_prime (p : ℕ) (h : p ∈ Q.primeFactors) : log (p:ℝ) ≤ wt Q p := by
  have hp := Nat.pos_of_mem_primeFactors h
  have he : Q.factorization p ≠ 0 := Finsupp.mem_support_iff.mp h
  apply log_le_log (by exact_mod_cast hp)
  exact_mod_cast (show p ≤ pp Q p from Nat.le_self_pow he _)

theorem wt_sum (hq : 0 < Q) : ∑ p ∈ Q.primeFactors, wt Q p = log (Q:ℝ) := by
  unfold wt
  rw [← log_prod (fun p hp => by exact_mod_cast (pp_pos hp).ne'),← Nat.cast_prod]
  rw [show (∏ p ∈ Q.primeFactors, pp Q p) = Q from (Nat.prod_primeFactors_pow_factorization hq.ne').symm]

theorem Base.mp_pos (b : Base q δ Q) (h : T ⊆ Q.primeFactors) :
    0 < modProduct δ Q T := by
  apply mul_pos (by exact_mod_cast b.dpos)
  exact prod_pos fun p hp => by exact_mod_cast pp_pos (h hp)

theorem Base.mp_log (b : Base q δ Q) (h : T ⊆ Q.primeFactors) :
    2 * log (modProduct δ Q T:ℝ) - log (q:ℝ) =
    2 * (∑ p ∈ T, wt Q p) - log (Q:ℝ) := by
  have hd : (0:ℝ) < δ := by exact_mod_cast b.dpos
  have hQ : (0:ℝ) < Q := by exact_mod_cast b.positive
  have hw (p : ℕ) (hp : p ∈ T) : (pp Q p:ℝ) ≠ 0 := by exact_mod_cast (pp_pos (h hp)).ne'
  unfold modProduct wt
  rw [b.eq]
  push_cast
  rw [log_mul hd.ne' (prod_ne_zero_iff.mpr hw),log_prod hw,
    log_mul (pow_ne_zero 2 hd.ne') hQ.ne',log_pow]
  push_cast
  ring

theorem Base.equal (b : Base q δ Q) (u : Bits) (i j : ℕ) :
    gram Q.primeFactors (wt Q) u i j =
      2 * log (modProduct δ Q (Q.primeFactors.filter fun p => u i p = u j p):ℝ) -
        log (q:ℝ) := by
  rw [b.mp_log (filter_subset _ _),← wt_sum b.positive,sum_filter,mul_sum,← sum_sub_distrib]
  unfold gram
  apply sum_congr rfl
  intro p _
  unfold sgn
  cases u i p <;> cases u j p <;> simp <;> ring

theorem Base.different (b : Base q δ Q) (u : Bits) (i j : ℕ) :
    -gram Q.primeFactors (wt Q) u i j =
      2 * log (modProduct δ Q (Q.primeFactors.filter fun p => u i p ≠ u j p):ℝ) -
        log (q:ℝ) := by
  rw [b.mp_log (filter_subset _ _),← wt_sum b.positive,sum_filter,mul_sum,← sum_sub_distrib]
  unfold gram
  rw [← sum_neg_distrib]
  apply sum_congr rfl
  intro p _
  unfold sgn
  cases u i p <;> cases u j p <;> simp <;> ring

theorem pair_bounds {d e x y X A H q G : ℝ} (hd : 0 < d) (he : 0 < e)
    (hx : A ≤ x) (hxy : x < y) (hy : y ≤ X) (ha : 0 ≤ A) (hh : 0 < H)
    (hq : 0 < q) (hX : X^2 = A^2+q*H)
    (hd' : d ≤ y-x) (he' : e ≤ y+x)
    (hg : G = 2*log d - log q) (hg' : -G = 2*log e - log q) :
    G ≤ log H ∧ -(2*log (2*X)-log q) ≤ G ∧
      G ≤ 2*log (2*H) - (2*log (2*X)-log q) := by
  have hp : 0 < X := by linarith
  have ha' : A < X := by linarith
  have hb : (X-A)*X ≤ q*H := by nlinarith
  have dl : d ≤ X-A := by linarith
  have hdx : d*X ≤ q*H := (mul_le_mul_of_nonneg_right dl hp.le).trans hb
  have hdd : d*d ≤ q*H := (mul_le_mul_of_nonneg_left (by linarith : d ≤ X) hd.le).trans hdx
  have h₁ := log_le_log (mul_pos hd hd) hdd
  have h₂ := log_le_log he (by linarith : e ≤ 2*X)
  have h₃ := log_le_log (mul_pos hd hp) hdx
  rw [log_mul hd.ne' hd.ne',log_mul hq.ne' hh.ne'] at h₁
  rw [log_mul hd.ne' hp.ne',log_mul hq.ne' hh.ne'] at h₃
  refine ⟨by linarith,by linarith,?_⟩
  rw [log_mul (by norm_num) hp.ne',log_mul (by norm_num) hh.ne']
  linarith

end
end Rudin.Signs
