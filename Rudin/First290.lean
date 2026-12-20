/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.MomentTrace

@[expose] public section


namespace Rudin
open Real Signs Distances RudinABC Test

/-- Comparison with the prime-power second moment removes ten further
rows of the finite search. -/
theorem exclude_290 (h : SpectralInput) (n : ℕ) (hn : 290 ≤ n) : Excluded n := by
  by_cases hu : 300 ≤ n
  · exact exclude_300 h.height n hu
  intro q a v r
  have hm := r.moment_lower (by omega) (by omega)
  have he := adaptive_height h r (by omega) (by omega)
  have hw : 1 ≤ widthAt n := (width_table ⟨n,by omega⟩ (by change 12 ≤ n; omega)).1
  have hw' : 0 < (widthAt n:ℝ) := by exact_mod_cast (show 0 < widthAt n from hw)
  by_cases h₀ : n = 290
  · subst n
    have hh := log_cap (n:=445) (a:=880) (b:=100) (x:=6.1)
      (by decide) (by decide) (by decide +kernel) (by norm_num)
    rw [show widthAt 290 = 445 by decide] at he
    norm_num only [Nat.cast_ofNat] at he hh hm
    linarith only [hm,he,hh]
  by_cases h₁ : n = 291
  · subst n
    have hh := log_cap (n:=449) (a:=882) (b:=100) (x:=6.114)
      (by decide) (by decide) (by decide +kernel) (by norm_num)
    rw [show widthAt 291 = 449 by decide] at he
    norm_num only [Nat.cast_ofNat] at he hh hm
    linarith only [hm,he,hh]
  have hw₂ : widthAt n ≤ 461 := (width_table ⟨n,by omega⟩ (by change 12 ≤ n; omega)).2.1
  have hh := log_cap (n:=461) (a:=885) (b:=100) (x:=6.135)
    (by decide) (by decide) (by decide +kernel) (by norm_num)
  have hw₃ := (log_le_log hw' (by exact_mod_cast hw₂ : (widthAt n:ℝ) ≤ (461:ℕ))).trans hh
  have hn₂ : 292 ≤ (n:ℝ) := by exact_mod_cast (by omega : 292 ≤ n)
  linarith only [hm,he,hw₃,hn₂]

theorem Profile.Comparison.maximum290 (h : Profile.Comparison) {N : ℕ} (hN : 31466 ≤ N) :
    Qmax N = QZ N 24 1 :=
  sharp_at (by omega) (exclude_290 h.spectral _ ((more_iff 289 N).mpr
    (by rw [show pos 289 = 31465 by decide]; omega)))

theorem Profile.Comparison.scales290 (h : Profile.Comparison) {N : ℕ} {a q : ℤ}
    (hN : 31611 ≤ N) (hj : Jump N) (hq : 0 < q) :
    QZ N q a = Qmax N ↔ ∃ b : ℕ, 0 < b ∧ q = 24 * (b:ℤ)^2 ∧ a = (b:ℤ)^2 := by
  rw [h.maximum290 (by omega)]
  constructor
  · intro he
    obtain ⟨i,rfl⟩ := (jump_iff N).mp hj
    have hi : 290 ≤ i := pos_strict.le_iff_le.mp
      (by rw [show pos 290=31610 by decide]; omega)
    rw [reference_count] at he
    exact (rigidity (exclude_290 h.spectral _ hi) (by omega) le_rfl hq
      (by omega : i < QZ (pos i+1) q a)).2
  · rintro ⟨b,hb',rfl,rfl⟩
    exact scaled_count _ _ hb'

end Rudin
