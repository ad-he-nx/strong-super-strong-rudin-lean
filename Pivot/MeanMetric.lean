module

public import Pivot.MeanDefs
public import OAI.NumberTheory.Beal.Cyclic.BridgeStability

@[expose] public section

/-!
Adapted from OpenAI, Apache-2.0, see OpenAI-LICENSE.
openai/math d8a83e95f2784780115951f4e26343f0de305676,
OAI/NumberTheory/Beal/Cyclic/BridgeBounds.lean, lines 15–168.
Changed namespace and visibility. The metric correction now uses the
exact mean over embeddings, with no uniform archimedean hypothesis.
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

def lp (v : FinPlace K) := log v.resPrime.val

lemma lp_pos (v : FinPlace K) : 0 < lp v :=
  log_pos (by exact_mod_cast v.resPrime.property.one_lt)

lemma total_primes (K : Type) [Field K] [NumberField K]
    {g : Nat.Primes → ℝ} (hg : g.HasFiniteSupport) :
    Weighted.Total (fun v : FinPlace K ↦ g v.resPrime * lp v) (primeSum g) :=
  total_resPrime K (hg.mul_left (fun p ↦ log p.val))

lemma total_vd (K : Type) [Field K] [NumberField K] (s : Shape) :
    Weighted.Total (fun v : FinPlace K ↦ s.vd v.resPrime.val * lp v) s.delta := by
  let p : Nat.Primes := ⟨s.n, s.n_prime⟩
  have he (q : Nat.Primes) (h : q ≠ p) : s.vd q.val = 0 := by
    have h' : q.val ≠ s.n := fun he ↦ h (Subtype.ext he)
    cases s <;> simp [Shape.vd, Shape.wild, h']
  have hf : Function.HasFiniteSupport (fun q : Nat.Primes ↦ s.vd q.val) :=
    (Set.finite_singleton p).subset (fun q h ↦ not_not.mp (fun hn ↦ h (he q hn)))
  have h := total_primes K hf
  rw [primeSum, finsum_eq_single _ p (fun q h ↦ by rw [he q h, zero_mul])] at h
  have hv : s.vd p.val * log p.val = s.delta := by
    change s.vd s.n * log s.n = s.delta
    cases s
    · norm_num [Shape.vd, Shape.wild, Shape.n, Shape.delta, Shape.e]
      rw [show (4:ℝ) = 2^2 by norm_num, sqrt_sq (by norm_num)]
    · norm_num [Shape.vd, Shape.wild, Shape.n, Shape.delta, Shape.e]
      rw [log_sqrt (by norm_num)]
      ring
  rwa [hv] at h

lemma delta_le_one (s : Shape) : s.delta ≤ 1 := by
  rw [s.delta_eq]
  refine (log_le_log s.D_pos (show _ ≤ 2 from ?_)).trans (by linarith [log_two_lt_d9])
  nlinarith [s.D_sq, sq_nonneg (s.e:ℝ)]

def content (s : Shape) (a b : K) (v : FinPlace K) : ℝ :=
  s.padMin (v.embedding a) (v.embedding b)

def corr (s : Shape) (w z : K) (v : FinPlace K) : ℝ :=
  s.corr (v.embedding w) (v.embedding z)

variable {s : Shape} {w z a b : K}

lemma corr_eq (s : Shape) (w z : K) (v : FinPlace K) :
    corr s w z v = log (max 1 (v.abv z)) + delta v (s.row w z) := by
  rw [corr, Shape.corr, ← s.map_row, ← s.map_row]
  simp [delta, sub_eq_add_neg]

lemma content_eq (hb : b ≠ 0) (hz : z ≠ 0) (ha : z^s.n * b = a) (v : FinPlace K) :
    content s a b v * lp v =
      -(2 / s.n * log (v.abv b)) - 2 * log (max 1 (v.abv z)) := by
  have hn : 0 < (s.n:ℝ) := by exact_mod_cast s.n_pos
  have hp : 0 < log (v.resPrime.val:ℝ) := lp_pos v
  rw [← ha, content, Shape.padMin, padVal, padVal, lp, v.norm_embedding, v.norm_embedding,
    map_mul, map_pow, log_mul (pow_ne_zero _ (v.abv.pos hz).ne') (v.abv.pos hb).ne', log_pow]
  rcases le_total 1 (v.abv z) with h | h
  · rw [max_eq_right h, min_eq_left, mul_assoc, div_mul_cancel₀ _ hp.ne']
    · field_simp; ring
    · gcongr; exact le_add_of_nonneg_left (mul_nonneg hn.le (log_nonneg h))
  · rw [max_eq_left h, log_one, min_eq_right, mul_assoc, div_mul_cancel₀ _ hp.ne']
    · ring
    · gcongr
      exact add_le_of_nonpos_left (mul_nonpos_of_nonneg_of_nonpos hn.le
        (log_nonpos (v.abv.nonneg _) h))

omit [NumberField K] in
lemma arch_eq (hw : s.Root w) (hb : b ≠ 0) (ha : z^s.n * b = a)
    (σ : K →+* ℂ) :
    log (size s σ (s.row w z)) + 2 / s.n * log ‖σ b‖ =
      s.delta + log (‖σ a‖ ^ ((2:ℝ)/s.n) + ‖σ b‖ ^ ((2:ℝ)/s.n)) := by
  have hn : 0 < (s.n:ℝ) := by exact_mod_cast s.n_pos
  have hp : 0 < ‖σ b‖ := by simp [hb]
  have he : ‖σ a‖ ^ ((2:ℝ)/s.n) = ‖σ z‖^2 * ‖σ b‖ ^ ((2:ℝ)/s.n) := by
    rw [← ha, map_mul, map_pow, norm_mul, norm_pow, mul_rpow (by positivity) hp.le,
      ← rpow_natCast_mul (norm_nonneg _), mul_div_cancel₀ _ hn.ne', rpow_two]
  simp only [size, Shape.map_row]
  rw [s.Q_row (hw.map σ), he,
    show ‖σ z‖^2 * ‖σ b‖ ^ ((2:ℝ)/s.n) + ‖σ b‖ ^ ((2:ℝ)/s.n) =
      (1 + ‖σ z‖^2) * ‖σ b‖ ^ ((2:ℝ)/s.n) by ring,
    log_mul s.D_pos.ne' (by positivity), log_mul (by positivity) (by positivity),
    log_rpow hp, s.delta_eq]
  ring

def metric (s : Shape) {R : Type} [Field R] (a b : R) (σ : R →+* ℂ) : ℝ :=
  log (‖σ a‖ ^ ((2:ℝ)/s.n) + ‖σ b‖ ^ ((2:ℝ)/s.n))

def average (s : Shape) (a b : K) : ℝ :=
  𝔼 σ : K →+* ℂ, metric s a b σ

lemma total_correction (hw : s.Root w) (hb : b ≠ 0) (hz : z ≠ 0)
    (ha : z^s.n * b = a) :
    ∃ C, Weighted.Total (fun v ↦ content s a b v * lp v + 2 * corr s w z v) C ∧
      ht s (s.row w z) ≤ average s a b + s.delta - C := by
  have hd := (total_wsum (finite_delta (s.row w z))).mul 2
  refine ⟨_, (hd.sub ((total_log b).mul (2 / s.n))).congr ?_, ?_⟩
  · intro v
    rw [content_eq hb hz ha, corr_eq]
    ring
  · have he : (𝔼 σ : K →+* ℂ, (log (size s σ (s.row w z)) + 2 / s.n * log ‖σ b‖)) =
        s.delta + average s a b := by
      calc
        _ = 𝔼 σ : K →+* ℂ, (s.delta + metric s a b σ) := by
          apply Finset.expect_congr rfl
          exact fun σ _ ↦ arch_eq hw hb ha σ
        _ = _ := by
          unfold average
          rw [Finset.expect_add_distrib, Finset.expect_const Finset.univ_nonempty]
    rw [Finset.expect_add_distrib, ← Finset.mul_expect] at he
    unfold ht
    exact le_of_eq (by linear_combination he)

def payment (s : Shape) (a b : K) (d : FinPlace K → ℝ) (v : FinPlace K) : ℝ :=
  (d v + content s a b v) * lp v

lemma eventually_norm (x : K) (hx : x ≠ 0) :
    ∀ᶠ v : FinPlace K in cofinite, ‖v.embedding x‖ = 1 := by
  simpa using Place.eventually_iff_fin.mp (Place.eventually_one hx)

lemma choose_flags (hlb : LocalBridge) {q : ℝ} (hq : 1 < q)
    (hw : s.Root w) (hz : z^s.n = a/b) (hr : a/b ≠ 0 ∧ a/b ≠ 1 ∧ a/b ≠ -1)
    {d : FinPlace K → ℝ}
    (hd : ∀ v : FinPlace K, s.Local v.resPrime q (v.embedding a / v.embedding b) (d v)) :
    (∀ v, corr s w z v ≤ s.vd v.resPrime.val * lp v) ∧
    (∀ᶠ v in cofinite, payment s a b d v ≤ 0) ∧
    ((∀ᶠ v in cofinite, payment s a b d v = 0) →
      ∃ F, Admissible s q hq (s.row w z) F (fun v ↦ d v * lp v - 2 * corr s w z v)) := by
  have hh (v : FinPlace K) :=
    hlb s v.resPrime q hq (v.embedding w) (v.embedding z) (v.embedding (a/b)) (d v)
      (hw.map _) (by rw [← map_pow, hz]) ((map_ne_zero _).mpr hr.1)
      (by rw [← map_one v.embedding]; exact v.embedding.injective.ne hr.2.1)
      (by simpa using v.embedding.injective.ne hr.2.2)
      (by rw [map_div₀]; exact hd v)
  refine ⟨fun v ↦ (hh v).1, ?_⟩
  choose F hfits hc hn he using fun v ↦ (hh v).2
  have hf : ∀ᶠ v in cofinite, payment s a b d v ≤ 0 ∧
      (payment s a b d v = 0 → (F v).Null) := by
    obtain ⟨ha, hb⟩ := div_ne_zero_iff.mp hr.1
    have hp : ∀ᶠ v : FinPlace K in cofinite, v.resPrime.val ≠ s.n := by
      simpa [eventually_cofinite] using FinPlace.finite_resPrime K s.n
    filter_upwards [hp, eventually_norm a ha, eventually_norm b hb,
      eventually_norm (a/b - 1) (sub_ne_zero.mpr hr.2.1),
      eventually_norm (a/b + 1) (by simpa only [← sub_neg_eq_add, ne_eq, sub_eq_zero]
        using hr.2.2)] with v hv hva hvb h₁ h₂
    rw [map_sub, map_one] at h₁
    rw [map_add, map_one] at h₂
    have hx : content s a b v = 0 := by
      rw [content, Shape.padMin, padVal, padVal, hva, hvb]
      simp
    rw [payment, hx, add_zero]
    obtain ⟨hd', hn'⟩ := he v hv h₁ h₂
    exact ⟨mul_nonpos_of_nonpos_of_nonneg hd' (lp_pos v).le, fun he ↦
      hn' ((mul_eq_zero.mp he).resolve_right (lp_pos v).ne')⟩
  refine ⟨hf.mono (fun v hv ↦ hv.1), fun hp ↦ ⟨F, ?_, ?_, hc, ?_⟩⟩
  · intro v
    rw [Flag.fits_iff]
    simpa only [s.map_row v.embedding] using hfits v
  · intro v hv he
    apply hn v hv
    simpa only [Flag.map_cross, s.map_row v.embedding, map_zero] using congrArg v.embedding he
  · filter_upwards [hf, hp] with v hv he
    exact hv.2 he

end RudinMean.Core
