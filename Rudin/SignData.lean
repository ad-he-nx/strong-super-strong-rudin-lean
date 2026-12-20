/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.LogSigns

@[expose] public section


/-! Arithmetic information supplied by a primitive short chain. The log
bounds are simultaneous for every subset of prime-power columns. -/
namespace Rudin
open Finset Real Signs

structure SignData (m Q H : ℕ) : Prop where
  positive : 0 < H
  large : H < Q
  span : 8*H < 3*m^2
  count : m ≤ 2^Q.primeFactors.card
  rank : ((m:ℝ)-1-Q.primeFactors.card)*log (Q:ℝ)^2 ≤
    (Q.primeFactors.card:ℝ)*(m-1:ℝ)*log (2*H:ℝ)^2
  compress : ∀ T ⊆ Q.primeFactors,
    (m:ℝ)*((∑ p ∈ T, wt Q p) - log (H:ℝ)) ≤
      2^T.card*(log (Q:ℝ)-log (H:ℝ))

private theorem col_data {m Q H : ℕ} (hm : 1 < m) (hh : 0 < H) (hQ : H < Q)
    (hs : 8*H < 3*m^2) {u : Bits} {c : ℝ}
    (hu : log (2*H:ℝ) ≤ c)
    (hp : ∀ i ∈ range m, ∀ j ∈ range m, i ≠ j →
      gram Q.primeFactors (wt Q) u i j ≤ log (H:ℝ) ∧
      -c ≤ gram Q.primeFactors (wt Q) u i j ∧
      gram Q.primeFactors (wt Q) u i j ≤ 2*log (2*H:ℝ) - c) :
    SignData m Q H := by
  have hw := wt_sum (hh.trans hQ)
  have hl := log_lt_log (by exact_mod_cast hh : (0:ℝ) < H)
    (by exact_mod_cast hQ : (H:ℝ) < Q)
  have hb : Bounds (range m) Q.primeFactors (wt Q) u (log (Q:ℝ)) c (log (2*H:ℝ)) :=
    ⟨wt_nonneg,hw,hu,fun i hi j hj h => (hp i hi j hj h).2.1,
      fun i hi j hj h => (hp i hi j hj h).2.2⟩
  have hc (T : Finset ℕ) (ht : T ⊆ Q.primeFactors) :=
    compression (I:=range m) (by simp; omega) ht wt_nonneg hw hl.le
      (u:=u) (fun i hi j hj h => (hp i hi j hj h).1)
  simp only [card_range] at hc
  refine ⟨hh,hQ,hs,?_,?_,hc⟩
  · have h := hc _ (Subset.refl _)
    rw [hw] at h
    have := le_of_mul_le_mul_right h (sub_pos.mpr hl)
    exact_mod_cast this
  · simpa only [card_range] using hb.rank (by rw [card_range]; exact_mod_cast hm)

set_option maxHeartbeats 1200000 in
theorem Rival.signsystem {n : ℕ} {q a : ℤ} {v : ℕ → ℕ}
    (r : Rival n q a v) :
    ∃ (Q : ℕ) (u : Bits) (c : ℝ), 0 < Q ∧ Q ≤ q.natAbs ∧ q.natAbs ≤ 4*Q ∧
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
  refine ⟨Q,u,c,b.positive,hδ.2,hδ.1,?_,?_,?_⟩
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

theorem Rival.signData {n : ℕ} {q a : ℤ} {v : ℕ → ℕ}
    (r : Rival n q a v) (hn : 144 ≤ n) :
    ∃ Q : ℕ, Q ≤ q.natAbs ∧ SignData (n+1) Q (v n) := by
  obtain ⟨Q,u,c,_,hq,hl,_,h₁,h₂⟩ := r.signsystem
  have hh : 0 < v n := by have := r.rise 0 n (by omega) le_rfl; omega
  have hspan := (Nat.mul_le_mul_left 8 r.short).trans_lt (pos_bound n)
  have hQ : v n < Q := by
    have hg := r.big_step hn
    rw [mul_pow] at hg
    norm_num at hg
    omega
  exact ⟨Q,hq,col_data (by omega) hh hQ hspan (c:=c) (u:=u) h₁ h₂⟩

end Rudin
