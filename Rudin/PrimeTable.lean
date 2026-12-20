/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.LogSigns
public import Mathlib.Data.Nat.Prime.Factorial

@[expose] public section


/-! Lower bounds on products of distinct primes by comparison with an
initial interval. The sieve need only *contain* all smaller primes. -/
namespace Rudin.Signs
open Finset Real

def possible (n : ℕ) : Bool :=
  if n ≤ 43 then decide n.Prime else decide (n.gcd (Nat.factorial 43) = 1)

def tbl : ℕ → ℕ × ℕ
 | 0 => (0,1)
 | n+1 => let r := tbl n
          if possible n then (r.1+1,r.2*n) else r

def sieve (K : ℕ) := (range K).filter (fun n => possible n = true)

theorem sieve_eval (K : ℕ) :
    (sieve K).card = (tbl K).1 ∧ ∏ p ∈ sieve K, p = (tbl K).2 := by
  induction K with
  | zero => simp [sieve,tbl]
  | succ K ih =>
    have hn : K ∉ sieve K := by simp [sieve]
    have he : sieve (K+1) = if possible K then insert K (sieve K) else sieve K := by
      unfold sieve
      rw [range_add_one,filter_insert]
    rw [he,tbl]
    cases possible K <;> simp [hn,ih.1,ih.2,mul_comm]

theorem sieve_pos {p K : ℕ} (h : p ∈ sieve K) : 0 < p := by
  have hh := (mem_filter.mp h).2
  exact Nat.pos_of_ne_zero fun he => by subst p; revert hh; decide

theorem sieve_mem {p K : ℕ} (hp : p.Prime) (hl : p < K) : p ∈ sieve K := by
  refine mem_filter.mpr ⟨mem_range.mpr hl,?_⟩
  unfold possible
  split
  · exact decide_eq_true hp
  · exact decide_eq_true (hp.coprime_factorial_of_lt (by omega : 43 < p)).gcd_eq_one

theorem log_sieve (K : ℕ) : ∑ p ∈ sieve K, log (p:ℝ) = log ((tbl K).2:ℝ) := by
  rw [← log_prod (fun p hp => by exact_mod_cast (sieve_pos hp).ne'),
    ← Nat.cast_prod,(sieve_eval K).2]

theorem log_lower {K : ℕ} (hk : 0 < K) (P : Finset ℕ)
    (hp : ∀ p ∈ P, p < K → p ∈ sieve K) :
    log ((tbl K).2:ℝ) + ((P.card:ℝ)-(tbl K).1) * log (K:ℝ) ≤
      ∑ p ∈ P, log (p:ℝ) := by
  let f (p : ℕ) := log (p:ℝ)-log (K:ℝ)
  have he : ∑ p ∈ sieve K, f p ≤ ∑ p ∈ P, f p := by
    have H (s : Finset ℕ) (h : s ⊆ P ∪ sieve K) :
        ∑ p ∈ s, f p = ∑ p ∈ P ∪ sieve K, if p ∈ s then f p else 0 := by
      rw [sum_ite_mem,inter_eq_right.mpr h]
    rw [H _ subset_union_right, H P subset_union_left]
    apply sum_le_sum
    intro p hm
    by_cases h : p ∈ P
    · by_cases h' : p ∈ sieve K
      · simp [h,h']
      · have hk' : K ≤ p := le_of_not_gt (fun hl => h' (hp p h hl))
        simp only [h,h',ite_true,ite_false]
        exact sub_nonneg.mpr (log_le_log (by exact_mod_cast hk) (by exact_mod_cast hk'))
    · have h' := (mem_union.mp hm).resolve_left h
      simp only [h,h',ite_true,ite_false]
      exact sub_nonpos.mpr (log_le_log (by exact_mod_cast sieve_pos h')
        (by exact_mod_cast (mem_range.mp (mem_filter.mp h').1).le))
  unfold f at he
  rw [sum_sub_distrib,sum_sub_distrib,log_sieve,sum_const,sum_const,
    nsmul_eq_mul,nsmul_eq_mul,(sieve_eval K).1] at he
  linarith

theorem lower_total {K Q : ℕ} (hk : 0 < K) (hQ : 0 < Q) :
    log ((tbl K).2:ℝ) + ((Q.primeFactors.card:ℝ)-(tbl K).1)*log (K:ℝ) ≤ log (Q:ℝ) := by
  rw [← wt_sum hQ]
  exact (log_lower hk _ (fun _ hp => sieve_mem (Nat.prime_of_mem_primeFactors hp))).trans
    (sum_le_sum wt_prime)

theorem lower_some {K l b Q : ℕ} (hk : 0 < K) (_hl : l ≤ K)
    (hc : (tbl l).1+b ≤ Q.primeFactors.card) :
    ∃ T ⊆ Q.primeFactors, T.card = b ∧
      log ((tbl K).2:ℝ)-log ((tbl l).2:ℝ) +
        ((b:ℝ)+(tbl l).1-(tbl K).1)*log (K:ℝ) ≤ ∑ p ∈ T, wt Q p := by
  let P := Q.primeFactors
  have hcard : b ≤ (P \ sieve l).card := by
    have h := le_card_sdiff (sieve l) P
    unfold P at *
    rw [(sieve_eval l).1] at h
    omega
  obtain ⟨T,ht,he⟩ := exists_subset_card_eq hcard
  have ht' : T ⊆ Q.primeFactors := ht.trans sdiff_subset
  have hd : Disjoint T (sieve l) := disjoint_left.mpr fun _ hp => (mem_sdiff.mp (ht hp)).2
  have hp (p : ℕ) (h : p ∈ T ∪ sieve l) (hk' : p < K) : p ∈ sieve K := by
    rcases mem_union.mp h with h|h
    · exact sieve_mem (Nat.prime_of_mem_primeFactors (ht' h)) hk'
    · exact mem_filter.mpr ⟨mem_range.mpr hk',(mem_filter.mp h).2⟩
  have h := log_lower hk _ hp
  rw [card_union_of_disjoint hd,he,sum_union hd,log_sieve,(sieve_eval l).1,
    Nat.cast_add] at h
  refine ⟨T,ht',he,?_⟩
  exact le_trans (by linarith : _ ≤ ∑ p ∈ T, log (p:ℝ))
    (sum_le_sum fun p hp => wt_prime p (ht' hp))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
theorem large_table : (tbl 2048).1 = 309 ∧ 2^2864 ≤ (tbl 2048).2 := by decide +kernel

end Rudin.Signs
