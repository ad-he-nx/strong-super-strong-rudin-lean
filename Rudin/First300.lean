/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.MidSpan
public import Rudin.Comparison

@[expose] public section


namespace Rudin
open Distances RudinABC

theorem exclude_300 (h : HeightInput) (n : ℕ) (hn : 300 ≤ n) : Excluded n := by
  by_cases hu : 313 ≤ n
  · exact large_exclude h.five n hu
  intro q a v r
  have sp := r.high_spacing h hn (by omega)
  have he : 682 ≤ v 8 := by
    have h₀ := (sp 0 (by omega)).1
    have h₄ := (sp 4 (by omega)).1
    norm_num at h₀ h₄
    omega
  have hg (j : ℕ) (hj : 8+4*j ≤ n) :
      682+j*(455+5*(n-300)) ≤ v (8+4*j) := by
    induction j with
    | zero => simpa using he
    | succ j ih =>
      have hh := ih (by omega)
      have := (sp (8+4*j) (by omega)).2 (by omega)
      rw [Nat.succ_mul,show 8+4*(j+1) = 8+4*j+4 by omega]
      omega
  have ht := ((hg 73 (by omega)).trans (r.le (by omega) le_rfl)).trans r.short
  have htab : ∀ i : Fin 13, pos (300+i.val) < 682+73*(455+5*i.val) := by decide +kernel
  have hh := htab ⟨n-300,by omega⟩
  change pos (300+(n-300)) < 682+73*(455+5*(n-300)) at hh
  rw [Nat.add_sub_of_le hn] at hh
  omega

theorem Profile.Comparison.maximum (h : Profile.Comparison) {N : ℕ} (hN : 33676 ≤ N) :
    Qmax N = QZ N 24 1 :=
  sharp_at (by omega) (exclude_300 h.spectral.height _ ((more_iff 299 N).mpr
    (by rw [show pos 299 = 33675 by decide]; omega)))

theorem Profile.Comparison.scales (h : Profile.Comparison) {N : ℕ} {a q : ℤ}
    (hN : 33826 ≤ N) (hj : Jump N) (hq : 0 < q) :
    QZ N q a = Qmax N ↔ ∃ b : ℕ, 0 < b ∧ q = 24 * (b:ℤ)^2 ∧ a = (b:ℤ)^2 := by
  rw [h.maximum (by omega)]
  constructor
  · intro he
    obtain ⟨i,rfl⟩ := (jump_iff N).mp hj
    have hi : 300 ≤ i := pos_strict.le_iff_le.mp
      (by rw [show pos 300=33825 by decide]; omega)
    rw [reference_count] at he
    exact (rigidity (exclude_300 h.spectral.height _ hi) (by omega) le_rfl hq
      (by omega : i < QZ (pos i+1) q a)).2
  · rintro ⟨b,hb',rfl,rfl⟩
    exact scaled_count _ _ hb'

end Rudin
