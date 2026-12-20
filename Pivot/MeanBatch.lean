module

public import Pivot.MeanSlot

@[expose] public section

/-!
One sign has six slots with a common minimum valuation. Work in log
units only after multiplying by lp. When that common content has
small absolute total, use the pointwise cap on the chosen score.
-/
set_option autoImplicit false
noncomputable section

open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Beal.Cyclic.Fiber
open OAI.NumberTheory.Beal.Cyclic.Bridge
open Spectral Weighted NumberField OAI.NumberTheory.Transcendence.Arith
open Filter Topology Real RudinPivot
open scoped Classical BigOperators

namespace RudinMean.Core

variable {K : Type} [Field K] [NumberField K]

lemma content_zero {a b : K} (hr : a/b ≠ 0) :
    ∀ᶠ v in cofinite, content Shape.square a b v = 0 := by
  obtain ⟨ha, hb⟩ := div_ne_zero_iff.mp hr
  filter_upwards [eventually_norm a ha, eventually_norm b hb] with v h₁ h₂
  simp [content, Shape.padMin, padVal, h₁, h₂]

lemma batch [IsGalois ℚ K] [IsTotallyComplex K]
    (hsi : SpectralInequality) (hlb : LocalBridge)
    {w : K} (hw : Shape.square.Root w)
    (a b z : Slots → K)
    (hz : ∀ i, z i ^ Shape.square.n = a i / b i)
    (hr : ∀ i, a i / b i ≠ 0 ∧ a i / b i ≠ 1 ∧ a i / b i ≠ -1)
    (hf : ∀ i, ∃ L ≤ (32:ℝ), Framed Shape.square (Shape.square.row w (z i)) L)
    (hA : ∀ i, 0 ≤ average Shape.square (a i) (b i))
    (d : Slots → FinPlace K → ℝ) (c m : FinPlace K → ℝ)
    (hd : ∀ i (v : FinPlace K), Shape.square.Local v.resPrime four.q
      (v.embedding (a i) / v.embedding (b i)) (d i v))
    (hc : ∀ i v, content Shape.square (a i) (b i) v = m v)
    (hcap : ∀ v, c v ≤ -0.09276 * m v)
    (hmean : ∀ v, 6 * c v ≤ ∑ i, (d i v + m v)) :
    Upper (fun v ↦ c v * lp v)
      ((∑ i, (average Shape.square (a i) (b i) + E)) / 6) := by
  let i₀ : Slots := (0,true)
  have hm : ∀ᶠ v in cofinite, m v = 0 := by
    filter_upwards [content_zero (hr i₀).1] with v h
    exact (hc i₀ v).symm.trans h
  refine ⟨?_,fun C hC ↦ ?_⟩
  · filter_upwards [hm] with v hv
    exact mul_nonpos_of_nonpos_of_nonneg ((hcap v).trans (by rw [hv,mul_zero])) (lp_pos v).le
  let M := wsum (fun v ↦ m v * lp v)
  have totalM : Weighted.Total (fun v ↦ m v * lp v) M := by
    apply total_wsum'
    filter_upwards [hm] with v hv
    rw [hv,zero_mul]
  apply (le_div_iff₀ (by norm_num : (0:ℝ)<6)).mpr
  rw [mul_comm C]
  by_cases hlo : M ≤ -9
  · have up (i : Slots) :
        Upper (payment Shape.square (a i) (b i) (d i))
          (average Shape.square (a i) (b i) + E) := by
      obtain ⟨L, le, frame⟩ := hf i
      exact one_slot hsi hlb hw (hz i) (hr i) frame le (hA i) (hd i)
        (totalM.congr fun v ↦ by rw [hc]) hlo
    apply combine up (hC.mul 6)
    intro v
    simp only [payment, hc, ← Finset.sum_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hmean v) (lp_pos v).le
  have cap := hC.le (totalM.mul (-0.09276)) fun v ↦ by
    rw [← mul_assoc (-0.09276)]
    exact mul_le_mul_of_nonneg_right (hcap v) (lp_pos v).le
  have hE : (0.83484:ℝ) ≤ E := by unfold E; linarith only [log_two_gt_d9]
  have ub : C ≤ E := by linarith only [cap, hlo, hE]
  have atLeast := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ ↦ show C ≤ average Shape.square (a i) (b i) + E from
      ub.trans (le_add_of_nonneg_left (hA i)))
  simpa only [Finset.sum_const,Finset.card_univ,Slots,Fintype.card_prod,
    Fintype.card_fin,Fintype.card_bool,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat,
    show (3:ℝ)*2 = 6 by norm_num] using atLeast

end RudinMean.Core
