module

public import Pivot.MeanField
public import OAI.NumberTheory.Beal.Cyclic.BridgeCyclicFrame
public import Mathlib.FieldTheory.Galois.GaloisClosure

@[expose] public section

/-!
Adapts OpenAI's field selection and transport to per-slot envelopes
and means of signed families. Apache-2.0, see OpenAI-LICENSE.
openai/math d8a83e95f2784780115951f4e26343f0de305676,
OAI/NumberTheory/Beal/Cyclic/Bridge.lean.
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

attribute [local instance] Bridge.qbar_alg Bridge.qbar_algClosure

private lemma exists_field {S : Set Qbar} (h : S.Finite) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : IsGalois ℚ K)
      (f : K →+* Qbar), S ⊆ Set.range f := by
  have := h.to_subtype
  let K := FiniteGaloisIntermediateField.adjoin ℚ S
  have hK : NumberField K := NumberField.of_module_finite ℚ K
  refine ⟨K, inferInstance, hK, ?_, K.toIntermediateField.val.toRingHom, ?_⟩
  · exact K.isGalois
  exact fun x hx ↦ ⟨⟨x, FiniteGaloisIntermediateField.subset_adjoin ℚ S hx⟩, rfl⟩

private lemma totally_complex {K : Type} [Field K] {s : Shape} {w : K} (h : s.Root w) :
    IsTotallyComplex K := by
  constructor
  intro v
  refine ⟨v.embedding, fun hv ↦ ?_, v.mk_embedding⟩
  exact (h.map v.embedding).conj_ne (RingHom.congr_fun hv w)

def Enveloped (w r : Qbar) : Prop :=
  ∃ R : Finset Qbar, r ∈ R ∧ R.card ≤ 32 ∧ (∀ t ∈ R, safe t) ∧ inverseStable w R

lemma transfer (hsi : SpectralInequality) (hlb : LocalBridge)
    (a b : Lab → Qbar) {w : Qbar} (hw : Shape.square.Root w)
    (cov : ∀ i, Enveloped w (a i / b i))
    {g : Nat.Primes → ℝ} (hg : g.HasFiniteSupport) {A : ℝ}
    (hA : RealFamily a b A) (hl : FiniteFamily a b g) :
    primeSum g ≤ A + E := by
  choose z hz using fun i ↦ IsAlgClosed.exists_pow_nat_eq (a i / b i) Shape.square.n_pos
  obtain ⟨K, _, _, _, f, hf⟩ := exists_field
    ((((Set.finite_range a).union (Set.finite_range b)).union (Set.finite_range z)).insert w)
  obtain ⟨w', rfl⟩ := hf (Set.mem_insert _ _)
  choose a' ha using fun i ↦ hf (show a i ∈ _ from .inr (.inl (.inl ⟨i, rfl⟩)))
  choose b' hb using fun i ↦ hf (show b i ∈ _ from .inr (.inl (.inr ⟨i, rfl⟩)))
  choose z' he using fun i ↦ hf (show z i ∈ _ from .inr (.inr ⟨i, rfl⟩))
  have hw' : Shape.square.Root w' := f.injective (by simpa [Shape.Root] using hw)
  have := totally_complex hw'
  have hz' (i) : z' i ^ Shape.square.n = a' i / b' i :=
    f.injective (by rw [map_pow, he, hz, map_div₀, ha, hb])
  have hm (i) : Enveloped (f w') (f (a' i / b' i)) := by
    rw [map_div₀, ha, hb]
    exact cov i
  refine field_transfer hsi hlb hw' a' b' z' hz' ?_ ?_ hg ?_ ?_
  · intro i
    obtain ⟨R, mem, _, hr, _⟩ := hm i
    obtain ⟨h₀, h₁, h₂⟩ := hr _ mem
    exact ⟨fun h ↦ h₀ (by rw [h, map_zero]), fun h ↦ h₁ (by rw [h, map_one]),
      fun h ↦ h₂ (by rw [h, map_neg, map_one])⟩
  · intro i
    obtain ⟨R, mem, count, hr, hs⟩ := hm i
    obtain ⟨L, hL, hf'⟩ := cyclic_framed Shape.square f R w' hw' hs hr
    refine ⟨L, hL.trans ?_, hf' (z' i) (by rw [hz']; exact mem)⟩
    have le : (R.card : ℝ) ≤ 32 := by exact_mod_cast count
    norm_num only [Shape.n, Nat.cast_ofNat]
    linarith only [le]
  · constructor
    · intro i σ
      obtain ⟨τ, rfl⟩ := Emb.exists_comp_eq f σ
      simpa only [metric, RingHom.comp_apply, ha, hb] using hA.1 i τ
    · intro i σ
      obtain ⟨τ, rfl⟩ := Emb.exists_comp_eq f σ
      simpa only [metric, RingHom.comp_apply, ha, hb] using hA.2 i τ
  · intro p σ
    obtain ⟨τ, rfl⟩ := Emb.exists_comp_eq f σ
    simpa only [RingHom.comp_apply, ha, hb] using hl p τ

end RudinMean.Core
