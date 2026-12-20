/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.SpanBridge
public import Pivot.MeanResult

@[expose] public section


/-!
Adapted from Evan Sinclair Smith, Pivot/MeanWindows.lean (Apache-2.0).
Changes: use a constant tangent at 12 and a weak bound on the final
mark. This permits exactly five hits and requires no lower bound of 13.
-/
noncomputable section
open Real RudinPivot RudinMean
open scoped Classical
namespace Rudin.Span

variable {K q a : ℕ}

lemma sumTwelve {n : Fin K → ℕ} (lo : 5 ≤ K)
    (thin : ∀ i, n i ≤ (K-4)*12) (i : Idx) :
    (∑ j ∈ Finset.range (K-4), gap (RudinMean.window n j) i) ≤ ((K-4:ℕ):ℝ)*12 := by
  let u (j : ℕ) : ℝ := extendMarks n (j+i.val)
  have h (j : ℕ) : gap (RudinMean.window n j) i = u (j+1) - u j := by
    change (extendMarks n (j+(i.val+1)) : ℝ) - extendMarks n (j+i.val) =
      (extendMarks n (j+1+i.val) : ℝ) - extendMarks n (j+i.val)
    rw [show j+(i.val+1) = j+1+i.val by omega]
  simp_rw [h]
  rw [Finset.sum_range_sub]
  have pos : 0 ≤ u 0 := Nat.cast_nonneg _
  refine (sub_le_self _ pos).trans ?_
  have index : K-4+i.val < K := by omega
  unfold u
  rw [extendMarks,dif_pos index]
  exact_mod_cast thin ⟨K-4+i.val,index⟩

lemma weightTwelve {n : Fin K → ℕ} (lo : 5 ≤ K)
    (thin : ∀ i, n i ≤ (K-4)*12) (i : Idx) {w : ℝ} (hw : 0 ≤ w) :
    (∑ j ∈ Finset.range (K-4), w*(gap (RudinMean.window n j) i - (12:ℝ))) ≤ 0 := by
  rw [← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_const,
    Finset.card_range,nsmul_eq_mul]
  exact mul_nonpos_of_nonneg_of_nonpos hw (sub_nonpos.mpr (sumTwelve lo thin i))

theorem averageTwelve (single : WindowGoal) (lo : 5 ≤ K)
    (hq : 0 < q) (ha : 0 < a) (cop : q.Coprime a) (n : Fin K → ℕ) (mono : StrictMono n)
    (thin : ∀ i, n i ≤ (K-4)*12) (hits : RudinWindow.OddHits q a n) :
    0.011595*log (q:ℝ) ≤ reference ((12:ℝ)) := by
  let x := (12:ℝ)
  have hx : 0 < x := by norm_num [x]
  have bound (j : ℕ) (mem : j ∈ Finset.range (K-4)) :
      x * (0.011595*log (q:ℝ)) ≤ x * reference x +
        weightA*(gap (RudinMean.window n j) 0 - x) + weightB*(gap (RudinMean.window n j) 1 - x) +
        weightC*(gap (RudinMean.window n j) 2 - x) + weightD*(gap (RudinMean.window n j) 3 - x) := by
    have hj := Finset.mem_range.mp mem
    have inc := windowStrict mono hj
    have p := gapPositive inc
    have u := single q a hq ha cop (RudinMean.window n j) inc (windowHits hits hj)
    exact (mul_le_mul_of_nonneg_left u hx.le).trans (windowTangent hx (p 0) (p 1) (p 2) (p 3))
  have h := Finset.sum_le_sum bound
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at h
  have e0 := weightTwelve lo thin 0 (show 0 ≤ weightA by norm_num [weightA,α])
  have e1 := weightTwelve lo thin 1 (show 0 ≤ weightB by norm_num [weightB,α])
  have e2 := weightTwelve lo thin 2 (show 0 ≤ weightC by norm_num [weightC,α])
  have e3 := weightTwelve lo thin 3 (show 0 ≤ weightD by norm_num [weightD,α])
  apply le_of_mul_le_mul_left _ hx
  apply le_of_mul_le_mul_left _ (show 0 < ((K-4:ℕ):ℝ) by exact_mod_cast (show 0 < K-4 by omega))
  dsimp only [x] at h ⊢
  linarith only [h,e0,e1,e2,e3]


set_option exponentiation.threshold 800 in
theorem twelve_step (hq : 0 < q)
    (h : 0.011595 * log (q:ℝ) ≤ reference 12) : q ≤ 10^660 := by
  have aux : log (q:ℝ) ≤ log ((10:ℝ)^660) := by
    unfold reference at h
    rw [show (12:ℝ) = 3*2^2 by norm_num,log_mul (by norm_num) (by norm_num),log_pow] at h
    rw [log_pow,show (10:ℝ)=2*5 by norm_num,log_mul (by norm_num) (by norm_num)]
    norm_num only [Nat.cast_ofNat] at h ⊢
    linarith only [h,log_two_lt_d9,log_three_lt_d9,log_two_gt_d9,log_five_gt_d9]
  exact_mod_cast (log_le_log_iff (by positivity) (by positivity)).mp aux

theorem strideTwelve : ∀ i : Fin 28, 4 ≤ i.val → pos i.val ≤ (i.val-3)*12 := by
  decide +kernel

variable {n : ℕ} {v : ℕ → ℕ}

theorem first_cap (r : Rival n q a v) (dv : 8 ∣ q) (hi : n < 28) : q ≤ 10^660 := by
  have hn := r.many
  have hq : 0 < q := by have := r.step; omega
  have ha : 0 < a := by have := r.positive; omega
  apply twelve_step hq
  apply averageTwelve (oneWindow (fun D => bridge D) (fun D => localBound D))
    (by omega : 5 ≤ n+1) hq ha (coprime r) (fun i => v i.val) _ _ (roots r dv)
  · intro i j h
    exact r.rise _ _ h (by omega)
  · intro i
    rw [show n+1-4 = n-3 by omega]
    exact ((r.le (by omega) le_rfl).trans r.short).trans (strideTwelve ⟨n,hi⟩ hn)

end Rudin.Span
