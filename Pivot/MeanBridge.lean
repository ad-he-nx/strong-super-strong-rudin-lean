module

public import Pivot.MeanGalois
public import Pivot.MeanEnvelope
public import Pivot.MeanLift
public import OAI.NumberTheory.Beal.SpectralBound.Inequality
public import OAI.NumberTheory.Beal.Cyclic.LocalEstimate

@[expose] public section

/-!
Bridge for the averaged window inequality. Uses the pivot signs from
Pivot.Total, the bounded local witness and the per-rotation arch estimate.
The analytic inputs are the OpenAI spectral comparison and local bridge.
-/
set_option autoImplicit false
noncomputable section

open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Beal.Cyclic.Fiber
open Spectral Real RudinPivot
open scoped Classical

namespace RudinMean

variable {q L : ℕ}

namespace Core

variable {D : Data q L} {d : Idx → Qbar}

lemma prime_gain (D : Data q L) :
    HasPrimeSum (g D)
      (0.02319 * log (D.b : ℝ) - α * D.logB - D.logC/3 - penalty * log 2) := by
  have b : HasPrimeSum D.e (log D.b) := HasPrimeSum.factorization _
  exact (((b.const_mul 0.02319).sub (D.primeB.const_mul α)).sub
    (D.primeC.div_const 3)).sub (HasPrimeSum.single Nat.prime_two penalty)

lemma common_pad {p : Nat.Primes} (σ : Qbar →+* Ext p)
    (z : Tri) (h : z.Good) (r : ∀ k, (z.rot k).Lift) (i : Slots) :
    Shape.square.padMin (σ ((r i.1).a i.2)) (σ (r i.1).b) =
      -spread p (σ z.u) (σ z.v) (σ z.t) / 6 := by
  obtain ⟨k,b⟩ := i
  rw [Tri.Lift.pad (h.rot k) σ (r k)]
  have same : spread p (σ (z.rot k).u) (σ (z.rot k).v) (σ (z.rot k).t) =
      spread p (σ z.u) (σ z.v) (σ z.t) := by
    obtain rfl|rfl|rfl : k=0 ∨ k=1 ∨ k=2 := by omega
    · rfl
    · exact rotateWidth ..
    · exact (rotateWidth ..).trans (rotateWidth ..)
  rw [same]

lemma real_family (hd : D.Roots d)
    (r : ∀ s k, ((T D d s).rot k).Lift) {A : ℝ} (h : ArchOK D d A) :
    RealFamily (fun j ↦ (r j.1 j.2.1).a j.2.2) (fun j ↦ (r j.1 j.2.1).b) A := by
  have e (σ : Qbar →+* ℂ) (s : Sign) (i : Slots) :
      metric Shape.square ((r s i.1).a i.2) (r s i.1).b σ = F σ ((T D d s).rot i.1) := by
    unfold metric
    rw [show (2:ℝ)/Shape.square.n=1 by norm_num [Shape.n], Real.rpow_one, Real.rpow_one]
    exact lift_log ((hd.flipped s).good.rot i.1) (r s i.1) i.2 σ
  constructor
  · rintro ⟨s,i⟩ σ
    exact (F_nonneg ((hd.flipped s).good.rot i.1) σ).trans_eq (e σ s i).symm
  intro i σ
  exact (Finset.sum_congr rfl (fun s _ ↦ e σ s i)).trans_le (h σ i.1)

lemma finite_family (hd : D.Roots d)
    (r : ∀ s k, ((T D d s).rot k).Lift) (h : LocalOK D) :
    FiniteFamily (fun j ↦ (r j.1 j.2.1).a j.2.2) (fun j ↦ (r j.1 j.2.1).b) (g D) := by
  intro p σ
  obtain ⟨c,hc,ge⟩ := h p (σ ∘ d) (hd.map σ)
  let m (s : Sign) := -spread p (σ (T D d s).u) (σ (T D d s).v) (σ (T D d s).t) / 6
  have cap (s) : At p σ (T D d s) (c s) ∧ c s ≤ -0.09276 * m s := by
    have hs := hc s
    unfold At m T
    simp only [Data.row,Data.mapU,Data.mapV,Data.mapT,Data.sign_map]
    refine ⟨hs.1,?_⟩
    change c s ≤ -0.09276 * (-D.w (flip (σ ∘ d) s) / 6)
    linarith only [hs.2]
  choose f hf pay using fun s ↦ localSlots (z:=T D d s) (hd.flipped s).good σ (r s) (cap s).1
  have eq (s : Sign) (i : Slots) :
      Shape.square.padMin (σ ((r s i.1).a i.2)) (σ (r s i.1).b) = m s :=
    common_pad σ (T D d s) (hd.flipped s).good (r s) i
  refine ⟨c,m,(fun j ↦ f j.1 j.2),fun j ↦ ⟨(hf j.1 j.2).1,eq j.1 j.2⟩,?_,ge⟩
  intro s
  exact ⟨(cap s).2,by simpa only [eq] using pay s⟩

lemma bridge_of (hsi : SpectralInequality) (hlb : LocalBridge)
    (D : Data q L) : BridgeGoal D := by
  intro d A hd hloc har
  let r (s : Sign) (k : Fin 3) : ((T D d s).rot k).Lift :=
    (Tri.mkLift ((hd.flipped s).good.rot k)).some
  obtain ⟨w,hw⟩ := Shape.square.exists_root Qbar
  rw [← (prime_gain D).eq]
  refine Core.transfer hsi hlb _ _ hw ?_ (prime_gain D).fin
    (real_family hd r har) (finite_family hd r hloc)
  rintro ⟨s,k,i⟩
  obtain ⟨R,mem,le,safeR,stable⟩ := envelope hd w k (fun t ↦ r t k)
  exact ⟨R,mem s i,le,safeR,stable⟩

end Core

theorem bridge (D : Data q L) : BridgeGoal D :=
  Core.bridge_of @Spectral.inequality localBridge D

end RudinMean
