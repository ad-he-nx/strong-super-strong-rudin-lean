module

public import Pivot.MeanTangent

@[expose] public section

/-! B3 (7). Sum the four increments over all consecutive windows of length five. -/
set_option autoImplicit false
noncomputable section
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open Real RudinPivot
open scoped Classical

namespace RudinMean

variable {K q a : ℕ}

def extendMarks (n : Fin K → ℕ) (j : ℕ) : ℕ :=
  if h : j < K then n ⟨j,h⟩ else 0

def window (n : Fin K → ℕ) (j : ℕ) (i : Fin 5) : ℕ :=
  extendMarks n (j+i.val)

lemma windowAt (n : Fin K → ℕ) {j : ℕ} (hj : j < K-4) (i : Fin 5) :
    window n j i = n ⟨j+i.val,by omega⟩ := by
  rw [window,extendMarks,dif_pos (by omega : j+i.val<K)]

lemma windowStrict {n : Fin K → ℕ} (mono : StrictMono n) {j : ℕ} (hj : j < K-4) :
    StrictMono (window n j) := by
  intro i k lt
  rw [windowAt n hj,windowAt n hj]
  exact mono (show j+i.val < j+k.val from Nat.add_lt_add_left lt j)

lemma windowHits {n : Fin K → ℕ} (hits : RudinWindow.OddHits q a n)
    {j : ℕ} (hj : j < K-4) : RudinWindow.OddHits q a (window n j) := by
  intro i
  rw [windowAt n hj]
  exact hits _

lemma sumIncrements {n : Fin K → ℕ} (lo : 13 ≤ K)
    (thin : ∀ i, 8*n i < 3*K^2) (i : Idx) :
    (∑ j ∈ Finset.range (K-4), gap (window n j) i) ≤ RudinWindow.Y K := by
  let u (j : ℕ) : ℝ := extendMarks n (j+i.val)
  have h (j : ℕ) : gap (window n j) i = u (j+1) - u j := by
    change (extendMarks n (j+(i.val+1)) : ℝ) - extendMarks n (j+i.val) =
      (extendMarks n (j+1+i.val) : ℝ) - extendMarks n (j+i.val)
    rw [show j+(i.val+1) = j+1+i.val by omega]
  simp_rw [h]
  rw [Finset.sum_range_sub]
  have pos : 0 ≤ u 0 := Nat.cast_nonneg _
  refine (sub_le_self _ pos).trans ?_
  have index : K-4+i.val < K := by omega
  have cap : 8*(n ⟨K-4+i.val,index⟩:ℝ) < 3*(K:ℝ)^2 := by
    exact_mod_cast thin ⟨K-4+i.val,index⟩
  unfold u
  rw [extendMarks,dif_pos index,RudinWindow.Y]
  linarith only [cap]

def meanStep (K : ℕ) : ℝ := RudinWindow.Y K / ((K-4:ℕ):ℝ)

lemma countPositive (lo : 13 ≤ K) : 0 < ((K-4:ℕ):ℝ) := by
  exact_mod_cast (show 0 < K-4 by omega)

lemma meanStepPositive (lo : 13 ≤ K) : 0 < meanStep K := by
  have hk : 0 < K := by omega
  exact div_pos (by unfold RudinWindow.Y; positivity) (countPositive lo)

lemma weightedSum {n : Fin K → ℕ} (lo : 13 ≤ K)
    (thin : ∀ i, 8*n i < 3*K^2) (i : Idx) {w : ℝ} (hw : 0 ≤ w) :
    (∑ j ∈ Finset.range (K-4), w*(gap (window n j) i - meanStep K)) ≤ 0 := by
  rw [← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_const,
    Finset.card_range,nsmul_eq_mul,meanStep,mul_div_cancel₀ _ (countPositive lo).ne']
  exact mul_nonpos_of_nonneg_of_nonpos hw (sub_nonpos.mpr (sumIncrements lo thin i))

theorem averageBound (single : WindowGoal) (lo : 13 ≤ K)
    (hq : 0 < q) (ha : 0 < a) (cop : q.Coprime a) (n : Fin K → ℕ) (mono : StrictMono n)
    (thin : ∀ i, 8*n i < 3*K^2) (hits : RudinWindow.OddHits q a n) :
    0.011595*log (q:ℝ) ≤ reference (meanStep K) := by
  let x := meanStep K
  have hx : 0 < x := meanStepPositive lo
  have bound (j : ℕ) (mem : j ∈ Finset.range (K-4)) :
      x * (0.011595*log (q:ℝ)) ≤ x * reference x +
        weightA*(gap (window n j) 0 - x) + weightB*(gap (window n j) 1 - x) +
        weightC*(gap (window n j) 2 - x) + weightD*(gap (window n j) 3 - x) := by
    have hj := Finset.mem_range.mp mem
    have inc := windowStrict mono hj
    have p := gapPositive inc
    have u := single q a hq ha cop (window n j) inc (windowHits hits hj)
    exact (mul_le_mul_of_nonneg_left u hx.le).trans (windowTangent hx (p 0) (p 1) (p 2) (p 3))
  have h := Finset.sum_le_sum bound
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at h
  have e0 := weightedSum lo thin 0 (show 0 ≤ weightA by norm_num [weightA,α])
  have e1 := weightedSum lo thin 1 (show 0 ≤ weightB by norm_num [weightB,α])
  have e2 := weightedSum lo thin 2 (show 0 ≤ weightC by norm_num [weightC,α])
  have e3 := weightedSum lo thin 3 (show 0 ≤ weightD by norm_num [weightD,α])
  apply le_of_mul_le_mul_left _ hx
  apply le_of_mul_le_mul_left _ (countPositive lo)
  dsimp only [x] at h ⊢
  linarith only [h,e0,e1,e2,e3]

end RudinMean
