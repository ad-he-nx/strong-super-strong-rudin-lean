module

public import Pivot.MeanMetric

@[expose] public section

/-!
The single-slot step adapts OpenAI, Apache-2.0, see OpenAI-LICENSE.
openai/math d8a83e95f2784780115951f4e26343f0de305676,
OAI/NumberTheory/Beal/Cyclic/BridgeBounds.lean, lines 169–211.
The premise is an actual total of content. The output may depend on
the slot. The comparison of fees uses the proved fourfold expense.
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

lemma fee {L : ℝ} (hL : 0 < L) (le : L ≤ 32) :
    Shape.square.delta + max 0 (log L + budget four.q) ≤ E := by
  have hexp : Shape.square.delta + max 0 (log 4 + budget four.q) + log 2 ≤ 2.020 := by
    simpa [expense,d_four,Fiber.s,Fiber.totalLoss] using expense_four
  have hlog : log L ≤ log 4 + 3 * log 2 := by
    have u := Real.log_le_log hL (le.trans
      (show (32:ℝ) ≤ 4 * 2^3 by norm_num))
    rw [Real.log_mul (by norm_num) (by norm_num), Real.log_pow] at u
    norm_num only [Nat.cast_ofNat] at u
    exact u
  have hh := le_max_right (0:ℝ) (log 4 + budget four.q)
  have hz := le_max_left (0:ℝ) (log 4 + budget four.q)
  unfold E
  rcases le_total 0 (log L + budget four.q) with h|h
  · rw [max_eq_right h]
    linarith only [hexp,hh,hlog]
  · rw [max_eq_left h]
    linarith only [hexp,hz,Real.log_two_gt_d9]

variable {K : Type} [Field K] [NumberField K]

def Upper (f : FinPlace K → ℝ) (B : ℝ) : Prop :=
  (∀ᶠ v in cofinite, f v ≤ 0) ∧ (∀ G, Weighted.Total f G → G ≤ B)

lemma one_slot [IsGalois ℚ K] [IsTotallyComplex K]
    (hsi : SpectralInequality) (hlb : LocalBridge)
    {w z a b : K} (hw : Shape.square.Root w) (hz : z^Shape.square.n = a/b)
    (hr : a/b ≠ 0 ∧ a/b ≠ 1 ∧ a/b ≠ -1)
    {L : ℝ} (hf : Framed Shape.square (Shape.square.row w z) L) (hle : L ≤ 32)
    (hA : 0 ≤ average Shape.square a b)
    {d : FinPlace K → ℝ}
    (hd : ∀ v : FinPlace K, Shape.square.Local v.resPrime four.q
      (v.embedding a / v.embedding b) (d v))
    {M : ℝ} (hm : Weighted.Total (fun v ↦ content Shape.square a b v * lp v) M)
    (hlo : M ≤ -9) :
    Upper (payment Shape.square a b d) (average Shape.square a b + E) := by
  obtain ⟨hd', hn, he⟩ := choose_flags hlb four.one_lt_q hw hz hr hd
  refine ⟨hn, fun G hG ↦ ?_⟩
  obtain ⟨flag, hF⟩ := he hG.eventually
  have hb := (div_ne_zero_iff.mp hr.1).2
  have hz' : z ≠ 0 := fun h ↦ hr.1 (by rw [← hz, h, zero_pow Shape.square.n_pos.ne'])
  obtain ⟨C, hC, hht⟩ := total_correction hw hb hz' ((eq_div_iff hb).mp hz)
  have hcle : C ≤ M + 2 * Shape.square.delta := hC.le
    (hm.add ((total_vd K Shape.square).mul 2)) fun v ↦
      add_le_add le_rfl (mul_le_mul_of_nonneg_left (hd' v) (by norm_num))
  have hH : 8 ≤ average Shape.square a b + Shape.square.delta - C := by
    linarith only [hcle, hlo, hA, delta_le_one Shape.square]
  have h := hF.bound hsi hf hH hht ((hG.sub hC).congr (fun v ↦ by unfold payment; ring))
  linarith only [h, fee hf.1 hle]

lemma combine {ι : Type} [Fintype ι]
    {f : ι → FinPlace K → ℝ} {p : FinPlace K → ℝ} {P : ℝ} {B : ι → ℝ}
    (hu : ∀ i, Upper (f i) (B i)) (hp : Weighted.Total p P)
    (h : ∀ v, p v ≤ ∑ i, f i v) : P ≤ ∑ i, B i := by
  have he (i) : ∀ᶠ v in cofinite, f i v = 0 := by
    filter_upwards [hp.eventually, eventually_all.mpr (fun j ↦ (hu j).1)] with v hv hn
    have hpos := h v
    rw [hv] at hpos
    have hs : ∑ j, f j v = 0 :=
      le_antisymm (Finset.sum_nonpos (fun j _ ↦ hn j)) hpos
    exact (Finset.sum_eq_zero_iff_of_nonpos (fun j _ ↦ hn j)).mp hs i (Finset.mem_univ i)
  have ht (i) := total_wsum' (he i)
  refine (hp.le (Weighted.Total.sum (fun i _ ↦ ht i)) h).trans ?_
  exact Finset.sum_le_sum fun i _ ↦ (hu i).2 _ (ht i)

end RudinMean.Core
