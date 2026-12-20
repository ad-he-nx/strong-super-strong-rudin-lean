module

public import Pivot.MeanDefs

@[expose] public section

/-! B3 (9). The two complementary signs and the disjoint-flip average. -/
set_option autoImplicit false
noncomputable section
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open Real RudinPivot
open scoped Classical

namespace RudinMean

variable {q L : ℕ} {D : Data q L} {d : Idx → ℂ} {i j : Idx}

lemma bracketParallelogram (x y : ℂ) :
    ‖x-y‖^2 + ‖x+y‖^2 = 2*(‖x‖^2+‖y‖^2) := by
  simp only [Complex.sq_norm,Complex.normSq_sub,Complex.normSq_add]
  ring

lemma bracketNorm (hd : D.Roots d) (i j : Idx) :
    ‖(D.x i:ℂ)*d j‖^2 = (D.x i:ℝ)^2 * |(D.D j:ℝ)| := by
  rw [norm_mul,mul_pow,Complex.norm_natCast,←norm_pow,hd j,Complex.norm_intCast]

lemma bracketProduct (hd : D.Roots d) (i j : Idx) :
    ‖D.edge d i j‖ * ‖D.mate d i j‖ =
      (D.b:ℝ)^2 * |((D.D j-D.D i:ℤ):ℝ)| := by
  rw [←norm_mul,hd.prod,norm_mul,norm_pow,Complex.norm_natCast,Complex.norm_intCast]

lemma bracketMoment (hd : D.Roots d) (i j : Idx) :
    (‖D.edge d i j‖ + ‖D.mate d i j‖)^2 =
      2*((D.x i:ℝ)^2 * |(D.D j:ℝ)| + (D.x j:ℝ)^2 * |(D.D i:ℝ)| +
        (D.b:ℝ)^2 * |(D.D j:ℝ)-(D.D i:ℝ)|) := by
  have h : ‖D.edge d i j‖^2 + ‖D.mate d i j‖^2 =
      2*((D.x i:ℝ)^2 * |(D.D j:ℝ)| + (D.x j:ℝ)^2 * |(D.D i:ℝ)|) := by
    rw [Data.edge,Data.mate,bracketParallelogram,bracketNorm hd,bracketNorm hd]
  have prod := bracketProduct hd i j
  rw [Int.cast_sub] at prod
  linarith only [h,prod]

lemma innerMoment (hd : D.Roots d) (h : (D.D j:ℝ) ≤ D.D i)
    (p : 0 ≤ (D.D j:ℝ)) :
    (‖D.edge d i j‖ + ‖D.mate d i j‖)^2 ≤ 4*((D.b:ℝ)^2 * (D.D i:ℝ)) := by
  rw [bracketMoment hd,abs_of_nonneg p,abs_of_nonneg (p.trans h),
    abs_of_nonpos (sub_nonpos.mpr h)]
  have e (k : Idx) : (D.x k:ℝ)^2 = (D.b:ℝ)^2 - (q:ℝ)*(D.D k:ℝ) :=
    eq_sub_of_add_eq (D.eqF (F:=ℝ) k)
  rw [e i,e j]
  linarith only [mul_nonneg (mul_nonneg (Nat.cast_nonneg (α:=ℝ) q) p) (p.trans h)]

lemma outerMoment (hd : D.Roots d) (pi : 0 ≤ (D.D i:ℝ))
    (nj : (D.D j:ℝ) ≤ 0) :
    (‖D.edge d i j‖ + ‖D.mate d i j‖)^2 ≤ 4*((D.b:ℝ)^2 * ((D.D i:ℝ)-D.D j)) := by
  rw [bracketMoment hd,abs_of_nonpos nj,abs_of_nonneg pi,
    abs_of_nonpos (sub_nonpos.mpr (nj.trans pi))]
  have e (k : Idx) : (D.x k:ℝ)^2 = (D.b:ℝ)^2 - (q:ℝ)*(D.D k:ℝ) :=
    eq_sub_of_add_eq (D.eqF (F:=ℝ) k)
  rw [e i,e j]
  exact le_of_eq (by ring)

lemma edgeFlip (D : Data q L) (d : Idx → ℂ) (ij : i ≠ j) (s : Sign) :
    D.edge (flip d (oneFlip i s)) i j = D.mate (flip d s) i j := by
  unfold Data.edge Data.mate RudinPivot.flip
  rw [flip_i,flip_j s ij]
  cases s i <;> simp [sub_eq_add_neg]

lemma fixedFlip (d : Idx → ℂ) (ij : i ≠ j) (s : Sign) :
    flip d (oneFlip i s) j = flip d s j := by
  unfold RudinPivot.flip
  rw [flip_j s ij]

lemma complementSum (f g f' : Sign → ℝ) (i : Idx)
    (hf : ∀ s, f (oneFlip i s) = f' s) (hg : ∀ s, g (oneFlip i s) = g s) :
    2*(∑ s, f s * g s) = ∑ s, (f s + f' s)*g s := by
  have eq : (∑ s, f' s * g s) = ∑ s, f s * g s := by
    calc
      _ = ∑ s, f (oneFlip i s) * g (oneFlip i s) := by
        simp only [hf,hg]
      _ = _ := Equiv.sum_comp (oneFlip i) (fun s => f s * g s)
  simp only [add_mul,Finset.sum_add_distrib,eq,two_mul]

lemma disjointMean (f g f' g' : Sign → ℝ) (i k : Idx)
    (fi : ∀ s, f (oneFlip i s) = f' s) (gi : ∀ s, g (oneFlip i s) = g s)
    (gk : ∀ s, g (oneFlip k s) = g' s)
    (fk : ∀ s, f (oneFlip k s) + f' (oneFlip k s) = f s + f' s)
    (A B : ℝ) (a : ∀ s, (f s + f' s)^2 ≤ 4*A)
    (b : ∀ s, (g s + g' s)^2 ≤ 4*B) :
    (∑ s, f s * g s) ≤ 8*(A+B) := by
  have u := complementSum f g f' i fi gi
  have v := complementSum g (fun s => f s + f' s) g' k gk fk
  have w : (∑ s, (g s + g' s)*(f s + f' s)) ≤ ∑ _s : Sign, 2*(A+B) := by
    apply Finset.sum_le_sum
    intro s _
    linarith only [a s,b s,sq_nonneg (g s+g' s-(f s+f' s))]
  simp only [Finset.sum_const,Finset.card_univ,signCard,nsmul_eq_mul] at w
  norm_num only [Nat.cast_ofNat] at w
  change 2*(∑ s, g s*(f s+f' s)) = _ at v
  have swap : (∑ s, g s*(f s+f' s)) = ∑ s, (f s+f' s)*g s := by
    apply Finset.sum_congr rfl
    intro s _
    exact mul_comm _ _
  rw [swap] at v
  linarith only [u,v,w]

end RudinMean
