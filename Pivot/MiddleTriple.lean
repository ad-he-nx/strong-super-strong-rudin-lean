module

public import Pivot.MiddlePacket

@[expose] public section

/-! The product bound for three real distances, summed over ordered
triples with a separate correction for repeats. -/
set_option autoImplicit false
noncomputable section
namespace RudinMiddle
open RudinShort

theorem add_dist (x y z : ℝ) :
    |x-y| + |y-z| = |z-x| ∨ |y-z| + |z-x| = |x-y| ∨ |z-x| + |x-y| = |y-z| := by
  simp only [abs_eq_max_neg,max_def]
  split_ifs <;> first | left; linarith | right; left; linarith | right; right; linarith

theorem step_three {a b c D : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (bound : c ≤ D) (join : a+b=c) :
    2*Real.log a+2*Real.log b+2*Real.log c ≤ 6*Real.log D-4*Real.log 2 := by
  have h := Real.log_le_log (by positivity : (0:ℝ)<(2*a)*(2*b))
    (show (2*a)*(2*b) ≤ c^2 by rw [←join]; nlinarith only [sq_nonneg (a-b)])
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by norm_num) ha.ne',
    Real.log_mul (by norm_num) hb.ne',Real.log_pow,Nat.cast_ofNat] at h
  linarith only [h,Real.log_le_log hc bound]

theorem three {a b c D : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (fa : a≤D) (fb : b≤D) (fc : c≤D)
    (join : a+b=c ∨ b+c=a ∨ c+a=b) :
    2*Real.log a+2*Real.log b+2*Real.log c ≤ 6*Real.log D-4*Real.log 2 := by
  rcases join with e|e|e
  · exact step_three ha hb hc fc e
  · linarith only [step_three hb hc ha fa e]
  · linarith only [step_three hc ha hb fb e]

theorem rotate {K : ℕ} (I : Finset (Fin K)) (f : Fin K → Fin K → Fin K → ℝ) :
    (∑ i ∈ I, ∑ j ∈ I, ∑ k ∈ I, f j k i) =
      ∑ i ∈ I, ∑ j ∈ I, ∑ k ∈ I, f i j k := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem from_triples {K : ℕ} (I : Finset (Fin K)) (three : 3 ≤ I.card)
    (g : Fin K → Fin K → ℝ) (symm : ∀ i j, g i j = g j i) (diag : ∀ i, g i i=0)
    (good : ∀ i j k, i ≠ j → j ≠ k → k ≠ i → g i j + g j k + g k i ≤ 0) :
    (∑ i ∈ I, ∑ j ∈ I, g i j) ≤ 0 := by
  let f (i j k : Fin K) := g i j - if i=j then 2*g i k else 0
  have point (i j k : Fin K) : f i j k + f j k i + f k i j ≤ 0 := by
    unfold f
    by_cases ij : i=j
    · subst j
      by_cases ki : k=i
      · subst k
        simp [diag]
      rw [ite_eq_left rfl,ite_eq_right ki,ite_eq_right (Ne.symm ki)]
      linarith only [diag i,symm i k]
    by_cases jk : j=k
    · subst k
      rw [ite_eq_left rfl,ite_eq_right ij,ite_eq_right (Ne.symm ij)]
      linarith only [diag j,symm i j]
    by_cases ki : k=i
    · subst k
      rw [ite_eq_left rfl,ite_eq_right ij,ite_eq_right (Ne.symm ij)]
      linarith only [diag i,symm i j]
    rw [ite_eq_right ij,ite_eq_right jk,ite_eq_right ki]
    linarith only [good i j k ij jk ki]

  have raw : (∑ i ∈ I, ∑ j ∈ I, ∑ k ∈ I, (f i j k+f j k i+f k i j)) ≤ 0 :=
    Finset.sum_nonpos fun i _ => Finset.sum_nonpos fun j _ =>
      Finset.sum_nonpos fun k _ => point i j k
  simp only [Finset.sum_add_distrib] at raw
  have once := rotate I f
  have twice := rotate I (fun i j k => f j k i)
  have non : (∑ i ∈ I, ∑ j ∈ I, ∑ k ∈ I, f i j k) ≤ 0 :=
    by linarith only [once,twice,raw]
  have right : (∑ i ∈ I, ∑ j ∈ I, ∑ k ∈ I, if i=j then 2*g i k else 0) =
      2*(∑ i ∈ I, ∑ j ∈ I, g i j) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.sum_comm,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.sum_ite_eq,ite_eq_left hi]
  unfold f at non
  simp only [Finset.sum_sub_distrib] at non
  rw [right] at non
  have left : (∑ i ∈ I, ∑ j ∈ I, ∑ _k ∈ I, g i j) =
      (I.card:ℝ)*(∑ i ∈ I, ∑ j ∈ I, g i j) := by
    simp only [Finset.sum_const,nsmul_eq_mul,Finset.mul_sum]
  rw [left] at non
  have h : (2:ℝ) < I.card := by exact_mod_cast three
  apply le_of_mul_le_mul_left _ (sub_pos.mpr h)
  linarith only [non]

theorem triple_upper {K : ℕ} (d : RudinShort.Chart K) (I : Finset (Fin K)) (many : 3≤I.card)
    (y : Fin K → ℝ) {D q : ℝ} (hd : 0<D) (hq : 0<q)
    (inj : ∀ i j, i ≠ j → 0 < |y i-y j|)
    (span : ∀ i j, |y i-y j| ≤ D)
    (price : ∀ i j, i ≠ j → Real.log q + d.gram i j ≤ 2*Real.log |y i-y j|) :
    (∑ i ∈ I, ∑ j ∈ I, d.gram i j) ≤
      (I.card:ℝ)*d.total + (I.card:ℝ)*((I.card:ℝ)-1) *
        (Real.log (D^2/q) - (4/3)*Real.log 2) := by
  let b := Real.log (D^2/q) - (4/3)*Real.log 2
  let g (i j : Fin K) := d.gram i j - ((if i=j then d.total-b else 0) + b)
  have sym (i j : Fin K) : g i j=g j i := by
    unfold g
    by_cases h : i=j
    · rw [h]
    · rw [d.symmetric,ite_eq_right h,ite_eq_right (Ne.symm h)]
  have diag (i : Fin K) : g i i=0 := by
    unfold g
    rw [d.diagonal,ite_eq_left rfl,sub_add_cancel,sub_self]
  have good (i j k : Fin K) (ij : i≠j) (jk : j≠k) (ki : k≠i) :
      g i j + g j k + g k i ≤ 0 := by
    have bound := three (inj i j ij) (inj j k jk) (inj k i ki)
      (span i j) (span j k) (span k i) (add_dist (y i) (y j) (y k))
    unfold g b
    rw [ite_eq_right ij,ite_eq_right jk,ite_eq_right ki,
      Real.log_div (by positivity) hq.ne',Real.log_pow,Nat.cast_ofNat]
    linarith only [price i j ij,price j k jk,price k i ki,bound]
  have raw := from_triples I many g sym diag good
  unfold g at raw
  simp only [Finset.sum_sub_distrib] at raw
  have row (i : Fin K) (hi : i ∈ I) :
      (∑ j ∈ I, ((if i=j then d.total-b else 0)+b)) =
        d.total+((I.card:ℝ)-1)*b := by
    rw [Finset.sum_add_distrib,Finset.sum_ite_eq,ite_eq_left hi,Finset.sum_const,nsmul_eq_mul]
    ring
  rw [Finset.sum_congr rfl row,Finset.sum_const,nsmul_eq_mul] at raw
  unfold b at raw
  linarith only [raw]

end RudinMiddle
