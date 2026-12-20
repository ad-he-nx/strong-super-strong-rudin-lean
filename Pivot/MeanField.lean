module

public import Pivot.MeanBatch

@[expose] public section

/-! Group the six slots for each sign, then add the signs. -/
set_option autoImplicit false
noncomputable section

open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Beal.Cyclic.Fiber
open OAI.NumberTheory.Beal.Cyclic.Bridge
open Spectral Weighted NumberField OAI.NumberTheory.Transcendence.Arith
open Filter Topology Real RudinPivot
open scoped Classical BigOperators

namespace RudinMean.Core

abbrev Lab := Sign × Slots

def RealFamily {R : Type} [Field R] (a b : Lab → R) (A : ℝ) : Prop :=
  (∀ j (σ : R →+* ℂ), 0 ≤ metric Shape.square (a j) (b j) σ) ∧
  ∀ i (σ : R →+* ℂ), (∑ s, metric Shape.square (a (s,i)) (b (s,i)) σ) ≤ 16 * A

def FiniteFamily {R : Type} [Field R] (a b : Lab → R) (g : Nat.Primes → ℝ) : Prop :=
  ∀ (p : Nat.Primes) (σ : R →+* Ext p),
    ∃ (c m : Sign → ℝ) (d : Lab → ℝ),
      (∀ j, Shape.square.Local p four.q (σ (a j) / σ (b j)) (d j) ∧
        Shape.square.padMin (σ (a j)) (σ (b j)) = m j.1) ∧
      (∀ s, c s ≤ -0.09276 * m s ∧ 6 * c s ≤ ∑ i, (d (s,i) + m s)) ∧
      16 * g p ≤ ∑ s, c s

variable {K : Type} [Field K] [NumberField K]

lemma mean_bound {a b : Lab → K} {A : ℝ} (hA : RealFamily a b A) :
    (∑ s : Sign, (∑ i : Slots,
      (average Shape.square (a (s,i)) (b (s,i)) + E)) / 6) ≤ 16 * (A + E) := by
  have step (i : Slots) :
      (∑ s, (average Shape.square (a (s,i)) (b (s,i)) + E)) ≤ 16 * (A + E) := by
    have avg : (∑ s, average Shape.square (a (s,i)) (b (s,i))) ≤ 16 * A := by
      unfold average
      rw [← Finset.expect_sum_comm]
      exact Finset.expect_le Finset.univ_nonempty fun σ _ ↦ hA.2 i σ
    rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,signCard,nsmul_eq_mul]
    push_cast
    linarith only [avg]
  rw [← Finset.sum_div,Finset.sum_comm]
  apply (div_le_iff₀ (by norm_num : (0:ℝ)<6)).mpr
  refine (Finset.sum_le_sum (fun i _ ↦ step i)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, show Fintype.card Slots = 6 by
    simp [Slots], nsmul_eq_mul, Nat.cast_ofNat, mul_comm]

lemma field_transfer [IsGalois ℚ K] [IsTotallyComplex K]
    (hsi : SpectralInequality) (hlb : LocalBridge)
    {w : K} (hw : Shape.square.Root w)
    (a b z : Lab → K)
    (hz : ∀ j, z j ^ Shape.square.n = a j / b j)
    (hr : ∀ j, a j / b j ≠ 0 ∧ a j / b j ≠ 1 ∧ a j / b j ≠ -1)
    (hf : ∀ j, ∃ L ≤ (32:ℝ), Framed Shape.square (Shape.square.row w (z j)) L)
    {g : Nat.Primes → ℝ} (hg : g.HasFiniteSupport) {A : ℝ}
    (hA : RealFamily a b A) (hl : FiniteFamily a b g) :
    primeSum g ≤ A + E := by
  choose c m d hslot hc hmean using fun v : FinPlace K ↦ hl v.resPrime v.embedding
  have pos (j : Lab) : 0 ≤ average Shape.square (a j) (b j) := by
    unfold average
    exact Finset.expect_nonneg fun σ _ ↦ hA.1 j σ
  have batches (s : Sign) :=
    batch hsi hlb hw (fun i ↦ a (s,i)) (fun i ↦ b (s,i)) (fun i ↦ z (s,i))
      (fun i ↦ hz (s,i)) (fun i ↦ hr (s,i)) (fun i ↦ hf (s,i)) (fun i ↦ pos (s,i))
      (fun i v ↦ d v (s,i)) (fun v ↦ c v s) (fun v ↦ m v s)
      (fun i v ↦ (hslot v (s,i)).1) (fun i v ↦ (hslot v (s,i)).2)
      (fun v ↦ (hc v s).1) (fun v ↦ (hc v s).2)
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 16)
  refine (combine batches ((total_primes K hg).mul 16) ?_).trans (mean_bound hA)
  intro v
  simp only [← Finset.sum_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hmean v) (lp_pos v).le

end RudinMean.Core
