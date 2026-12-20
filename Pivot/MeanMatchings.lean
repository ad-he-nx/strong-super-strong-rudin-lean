module

public import Pivot.MeanBrackets

@[expose] public section

/-! B3 (10). The matching mean and the exact sum of all six logarithms. -/
set_option autoImplicit false
noncomputable section
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open Real RudinPivot
open scoped Classical

namespace RudinMean

variable {q L : ℕ} {D : Data q L} {d : Idx → ℂ}

lemma matchingMean (hd : D.Roots d) (i j k : Idx)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (il : i ≠ 3) (kl : k ≠ 3)
    (hi : (D.D j:ℝ) ≤ D.D i) (hj : 0 ≤ (D.D j:ℝ))
    (hk : 0 ≤ (D.D k:ℝ)) (hl : (D.D 3:ℝ) ≤ 0)
    (hs : (D.D i:ℝ) + D.D k - D.D 3 ≤ S D) :
    (∑ s : Sign, ‖D.edge (flip d s) i j‖ * ‖D.edge (flip d s) k 3‖) ≤
      8*((D.b:ℝ)^2 * S D) := by
  have bound := disjointMean
    (fun s => ‖D.edge (flip d s) i j‖) (fun s => ‖D.edge (flip d s) k 3‖)
    (fun s => ‖D.mate (flip d s) i j‖) (fun s => ‖D.mate (flip d s) k 3‖) i k
    (fun s => congrArg (fun z : ℂ => ‖z‖) (edgeFlip D d ij s))
    (by intro s; simp only [Data.edge,fixedFlip d ik,fixedFlip d il])
    (fun s => congrArg (fun z : ℂ => ‖z‖) (edgeFlip D d kl s))
    (by intro s; simp only [Data.edge,Data.mate,fixedFlip d ik.symm,fixedFlip d jk.symm])
    ((D.b:ℝ)^2 * (D.D i:ℝ)) ((D.b:ℝ)^2 * ((D.D k:ℝ)-D.D 3))
    (fun s => innerMoment (hd.flipped s) hi hj)
    (fun s => outerMoment (hd.flipped s) hk hl)
  refine bound.trans ?_
  linarith only [mul_le_mul_of_nonneg_left hs (sq_nonneg (D.b:ℝ))]

lemma shapeReal (hs : shape D) :
    (D.D 1:ℝ) ≤ D.D 0 ∧ (D.D 2:ℝ) ≤ D.D 1 ∧ 0 < (D.D 2:ℝ) ∧ (D.D 3:ℝ) ≤ 0 := by
  exact ⟨by exact_mod_cast hs.1.le, by exact_mod_cast hs.2.1.le,
    by exact_mod_cast hs.2.2.1, by exact_mod_cast hs.2.2.2.le⟩

lemma sPositive (hs : shape D) : 0 < S D := by
  obtain ⟨a,b,c,e⟩ := shapeReal hs
  unfold S
  linarith only [a,b,c,e]

lemma allMatchings (hs : shape D) (hd : D.Roots d) :
    (∑ s, ‖D.u (flip d s)‖) ≤ 8*((D.b:ℝ)^2 * S D) ∧
    (∑ s, ‖D.v (flip d s)‖) ≤ 8*((D.b:ℝ)^2 * S D) ∧
    (∑ s, ‖D.t (flip d s)‖) ≤ 8*((D.b:ℝ)^2 * S D) := by
  obtain ⟨a,b,c,e⟩ := shapeReal hs
  have u := matchingMean hd 0 1 2 (by decide) (by decide) (by decide) (by decide)
    (by decide) a (c.le.trans b) c.le e (by unfold S; linarith only [b])
  have v := matchingMean hd 0 2 1 (by decide) (by decide) (by decide) (by decide)
    (by decide) (b.trans a) c.le (c.le.trans b) e le_rfl
  have t := matchingMean hd 1 2 0 (by decide) (by decide) (by decide) (by decide)
    (by decide) b c.le (c.le.trans (b.trans a)) e (by unfold S; rw [add_comm])
  simp only [Data.u,Data.v,Data.t,norm_mul,norm_neg]
  rw [show (∑ s, ‖D.edge (flip d s) 0 3‖ * ‖D.edge (flip d s) 1 2‖) =
       ∑ s, ‖D.edge (flip d s) 1 2‖ * ‖D.edge (flip d s) 0 3‖ by
      apply Finset.sum_congr rfl; intro s _; exact mul_comm _ _]
  exact ⟨u,v,t⟩

lemma edgeLogMean (hd : D.Roots d) :
    (∑ s : Sign, sixSum (fun i j => log ‖D.edge (flip d s) i j‖)) =
      96*log D.b + 8*D.logC := by
  let h (i j : Idx) : ℝ := 2*log D.b + log (D.D j - D.D i).natAbs
  have each (i j : Idx) (ij : i ≠ j) :
      (∑ s, log ‖D.edge (flip d s) i j‖) = 8 * h i j := by
    apply halfMean i
    intro s
    have r := hd.flipped s
    have pos : (D.b:ℝ) ≠ 0 := by exact_mod_cast D.pos.ne'
    have dif : ((D.D j-D.D i).natAbs:ℝ) ≠ 0 := by
      exact_mod_cast (Int.natAbs_pos.mpr (D.sep_ne ij)).ne'
    unfold h
    rw [edgeFlip D d ij,←log_mul (norm_ne_zero_iff.mpr (r.e_ne ij))
      (norm_ne_zero_iff.mpr (r.m_ne ij)), bracketProduct r,Data.absCast,
      log_mul (pow_ne_zero _ pos) dif,log_pow,Nat.cast_ofNat]
  rw [sixMean (f:=fun s i j => log ‖D.edge (flip d s) i j‖) (g:=h) each]
  unfold Data.logC sixSum h
  ring

lemma matchingLogMean (hd : D.Roots d) :
    (∑ s, (log ‖D.u (flip d s)‖ + log ‖D.v (flip d s)‖ +
      log ‖D.t (flip d s)‖)) = 96*log D.b + 8*D.logC := by
  rw [← edgeLogMean hd]
  apply Finset.sum_congr rfl
  intro s _
  have ne (i j : Idx) (h : i ≠ j) := norm_ne_zero_iff.mpr ((hd.flipped s).e_ne h)
  simp only [Data.u,Data.v,Data.t,norm_neg,norm_mul,sixSum]
  rw [log_mul (ne 0 1 (by decide)) (ne 2 3 (by decide)),
    log_mul (ne 0 2 (by decide)) (ne 1 3 (by decide)),
    log_mul (ne 0 3 (by decide)) (ne 1 2 (by decide))]

end RudinMean
