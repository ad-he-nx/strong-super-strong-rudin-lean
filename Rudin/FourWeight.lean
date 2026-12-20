/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.OddTrace
public import Rudin.FourColumns

@[expose] public section


namespace Rudin
open Finset Real Signs

set_option maxHeartbeats 1200000 in
private theorem Rival.column_system {n : ℕ} {q a : ℤ} {v : ℕ → ℕ}
    (r : Rival n q a v) :
    ∃ (Q : ℕ) (u : Bits) (c : ℝ), (∃ δ, Base q δ Q) ∧ Q ≤ q.natAbs ∧ q.natAbs ≤ 4*Q ∧
      c+log (q:ℝ) = 2*log 2 + log ((q:ℝ)*v n+a) ∧ log (2*v n:ℝ) ≤ c ∧
      ∀ i ∈ range (n+1), ∀ j ∈ range (n+1), i ≠ j →
        gram Q.primeFactors (wt Q) u i j ≤ log (v n:ℝ) ∧
        -c ≤ gram Q.primeFactors (wt Q) u i j ∧
        gram Q.primeFactors (wt Q) u i j ≤ 2*log (2*v n:ℝ) - c := by
  have hn := r.many
  have hq : 0 < q := by have := r.step; omega
  obtain ⟨δ,Q,b⟩ := base hq
  have hδ : q.natAbs ≤ 4*Q ∧ Q ≤ q.natAbs := by
    have hh := b.eq
    rcases b.scale with h|h <;> rw [h] at hh <;> norm_num at hh <;> omega
  have hh : 0 < v n := by have := r.rise 0 n (by omega) le_rfl; omega
  obtain ⟨x,hx,hr⟩ := r.roots hq
  have h₀ := hx 0 (Nat.zero_le _)
  rw [r.start,Nat.cast_zero,mul_zero,zero_add] at h₀
  have hcop : IsCoprime ((x 0:ℤ)^2) q := h₀.symm ▸ r.primitive
  have hd (i : ℕ) (hi : i ≤ n) : q ∣ (x i:ℤ)^2-(x 0:ℤ)^2 :=
    ⟨v i, by rw [hx i hi,h₀]; ring⟩
  let u : Bits := fun i => bit δ Q (x 0) (x i)
  let c := 2*log (2*x n:ℝ)-log (q:ℝ)
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
  have hx' : 0 < x n := by have := hr 0 n (by omega) le_rfl; omega
  have hX : (x n:ℝ)^2 = (x 0:ℝ)^2+(q:ℝ)*(v n:ℝ) := by
    exact_mod_cast (show (x n:ℤ)^2 = (x 0:ℤ)^2+q*(v n:ℤ) by rw [hx n le_rfl,h₀]; ring)
  have hl (i : ℕ) (hi : i ≤ n) : x 0 ≤ x i ∧ x i ≤ x n := by
    constructor
    · rcases (Nat.zero_le i).eq_or_lt with he|he
      · rw [he]
      · exact (hr 0 i he hi).le
    · exact hi.eq_or_lt.elim (fun h => h ▸ le_rfl) fun h => (hr i n h le_rfl).le
  refine ⟨Q,u,c,⟨δ,b⟩,hδ.2,hδ.1,?_,?_,?_⟩
  · have he : (q:ℝ)*v n+a = (x n:ℝ)^2 := by exact_mod_cast (hx n le_rfl).symm
    unfold c
    rw [he,log_pow,log_mul (by norm_num) (by positivity)]
    push_cast
    ring
  · have h₁ : 2*(v n:ℝ)*(q:ℝ) ≤ (2*x n:ℝ)^2 := by nlinarith [sq_nonneg (x 0:ℝ)]
    have hl' := log_le_log (by positivity) h₁
    rw [log_mul (by positivity) hq'.ne',log_pow] at hl'
    unfold c
    push_cast at hl'
    linarith
  · intro i hi j hj hne
    have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
    have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
    wlog hij : i < j generalizing i j
    · have he : gram Q.primeFactors (wt Q) u i j = gram Q.primeFactors (wt Q) u j i := by
        unfold gram
        exact sum_congr rfl fun p _ => by rw [mul_comm (sgn u i p)]
      rw [he]
      exact this j hj i hi hne.symm hj' hi' (by omega)
    have he := b.equal u i j
    have hf := b.different u i j
    have hpair' := b.pair hcop (hd i hi') (hd j hj')
    refine pair_bounds (x:=(x i:ℝ)) (y:=(x j:ℝ)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ hq' hX ?_ ?_ he hf
    · exact_mod_cast b.mp_pos (filter_subset _ _)
    · exact_mod_cast b.mp_pos (filter_subset _ _)
    · exact_mod_cast (hl i hi').1
    · exact_mod_cast hr i j hij hj'
    · exact_mod_cast (hl j hj').2
    · positivity
    · positivity
    · have hdiff := dvd_neg.mpr hpair'.1
      rw [neg_sub] at hdiff
      have h := Int.le_of_dvd (by have := hr i j hij hj'; omega :
        (0:ℤ) < (x j:ℤ) - x i) hdiff
      have h' := (Int.cast_le (R:=ℝ)).mpr h
      rw [Int.cast_sub,Int.cast_natCast,Int.cast_natCast] at h'
      exact h'
    · have h := Int.le_of_dvd (by have := hr i j hij hj'; omega :
        (0:ℤ) < (x i:ℤ) + x j) hpair'.2
      rw [add_comm]
      have h' := (Int.cast_le (R:=ℝ)).mpr h
      rw [Int.cast_add,Int.cast_natCast,Int.cast_natCast] at h'
      exact h'

theorem Signs.Base.heavy {δ Q : ℕ} {q : ℤ} (b : Base q δ Q) :
    ∃ T ⊆ Q.primeFactors, T.card ≤ columns q.natAbs ∧
      log (Q:ℝ) ≤ (∑ p ∈ T, wt Q p) + 1 := by
  have hd : Q ∣ q.natAbs := by
    have := b.Qdvd
    simpa using Int.natAbs_dvd_natAbs.mpr this
  have hn : q.natAbs ≠ 0 := by
    have h := b.eq
    have := b.positive
    rcases b.scale with hδ|hδ <;> rw [hδ] at h <;> norm_num at h <;> omega
  have hs : Q.primeFactors ⊆ q.natAbs.primeFactors := by
    intro p hp
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
      (Nat.dvd_of_mem_primeFactors hp).trans hd,hn⟩
  have hh : (Q.primeFactors.erase 2).card ≤ (q.natAbs.primeFactors.erase 2).card :=
    card_le_card (erase_subset_erase 2 hs)
  rw [←wt_sum b.positive,columns]
  by_cases hp : 2 ∈ Q.primeFactors
  · have he := card_erase_of_mem hp
    have ht := card_pos.mpr ⟨2,hp⟩
    split
    next => exact ⟨_,Subset.refl _,by omega,by linarith⟩
    next hu =>
      have hf : ¬ 4 ∣ Q := by
        intro h4
        rcases b.scale with hδ|hδ
        · exact b.odd hδ h4
        · have hb := b.eq
          rw [hδ] at hb
          norm_num at hb
          omega
      have he' : Q.factorization 2 = 1 := by
        have h₁ : ¬ 2 ≤ Q.factorization 2 := fun hh =>
          hf ((Nat.prime_two.pow_dvd_iff_le_factorization b.positive.ne').mpr hh)
        have h₂ : Q.factorization 2 ≠ 0 := Finsupp.mem_support_iff.mp hp
        omega
      refine ⟨_,erase_subset _ _,by simpa using hh,?_⟩
      rw [←sum_erase_add _ _ hp]
      apply add_le_add_right
      rw [wt,pp,he',pow_one,Nat.cast_ofNat]
      linarith [log_two_lt_d9]
  · rw [erase_eq_of_notMem hp] at hh
    exact ⟨_,Subset.refl _,by omega,by linarith⟩

theorem Rival.four_log {n : ℕ} {a q : ℤ} {v : ℕ → ℕ}
    (r : Rival n q a v) (hc : columns q.natAbs ≤ 4) (hv : v n ≤ 512) :
    log (q.natAbs:ℝ) < 102 := by
  obtain ⟨Q,u,c,⟨δ,b⟩,_,hle,_,hu,hp⟩ := r.column_system
  have hn := r.many
  have h₀ : 0 < v n := by have := r.rise 0 n (by omega) le_rfl; omega
  have hs : range 5 ⊆ range (n+1) := range_mono (by omega)
  have he : Bounds (range 5) Q.primeFactors (wt Q) u (log (Q:ℝ)) c (log (2*v n:ℝ)) :=
    ⟨wt_nonneg,wt_sum b.positive,hu,fun i hi j hj h => (hp i (hs hi) j (hs hj) h).2.1,
      fun i hi j hj h => (hp i (hs hi) j (hs hj) h).2.2⟩
  have h₁ : 0 ≤ log (2*v n:ℝ) := log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2*v n))
  have h₂ : log (2*v n:ℝ) ≤ 10 := by
    have hl := log_le_log (by positivity : 0 < (2*v n:ℝ))
      (by exact_mod_cast (by omega : 2*v n ≤ 2^10) : (2*v n:ℝ) ≤ 2^10)
    rw [log_pow] at hl
    norm_num only [Nat.cast_ofNat] at hl
    linarith only [log_two_lt_d9,hl]
  obtain ⟨T,ht,hcard,hm⟩ := b.heavy
  have hl := he.four_small (by nlinarith) ht (hcard.trans hc) hm
  have hq : 0 < q.natAbs := by have := r.step; omega
  have hQ := b.positive
  have hh := log_le_log (by positivity : 0 < (q.natAbs:ℝ))
    (by exact_mod_cast hle : (q.natAbs:ℝ) ≤ 4*Q)
  rw [log_mul (by norm_num) (by positivity),show (4:ℝ) = 2^2 by norm_num,log_pow] at hh
  norm_num only [Nat.cast_ofNat] at hh
  linarith only [hl,hh,log_two_lt_d9]

theorem Rival.four_step {n : ℕ} {a q : ℤ} {v : ℕ → ℕ}
    (r : Rival n q a v) (hc : columns q.natAbs ≤ 4) (hv : v n ≤ 512) :
    q ≤ 10^45 := by
  by_contra! h
  have hl := r.four_log hc hv
  have hh := log_le_log (by norm_num : (0:ℝ) < 10^45)
    (by exact_mod_cast (show 10^45 ≤ q.natAbs by omega) : (10:ℝ)^45 ≤ q.natAbs)
  rw [log_pow,show (10:ℝ) = 2*5 by norm_num,log_mul (by norm_num) (by norm_num)] at hh
  norm_num only [Nat.cast_ofNat] at hh
  linarith only [hh,hl,log_two_gt_d9,log_five_gt_d9]

end Rudin
