/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.MidProduct

@[expose] public section


namespace Rudin
open RudinABC
variable {N : ℕ} {a q : ℤ}

theorem strong_mid (hN : 8627 ≤ N) (hq : 0 < q)
    (hu : q.natAbs ≤ 10^(358+3*(QZ N 24 1-152))) :
    QZ N q a ≤ QZ N 24 1 := by
  have hn : 152 ≤ QZ N 24 1 := (more_iff 151 N).mpr
    (by rw [show pos 151 = 8626 by decide]; omega)
  apply individual_bound hq (by omega)
  intro Q A u hle r
  have := r.mid_exponential hn
  have := r.step
  omega

theorem jump_mid (hN : 8703 ≤ N) (hj : Jump N) (hq : 0 < q)
    (hu : q.natAbs ≤ 10^(358+3*(QZ N 24 1-153))) :
    QZ N q a = QZ N 24 1 ↔ ∃ b : ℕ, 0 < b ∧ q = 24 * (b:ℤ)^2 ∧ a = (b:ℤ)^2 := by
  constructor
  · intro he
    obtain ⟨i,rfl⟩ := (jump_iff N).mp hj
    have hi : 152 ≤ i := by
      have hh : pos 152 ≤ pos i := by rw [show pos 152=8702 by decide]; omega
      exact pos_strict.le_iff_le.mp hh
    rw [reference_count] at he hu
    have h : ∀ ⦃Q A u⦄, Q ≤ q → Rival i Q A u → False := by
      intro Q A u hle r
      have := r.mid_exponential hi
      have := r.step
      rw [show i+1-153=i-152 by omega] at hu
      omega
    exact (rigidity_bounded h (by omega) le_rfl hq (by omega : i < QZ (pos i+1) q a)).2
  · rintro ⟨b,hb',rfl,rfl⟩
    exact scaled_count _ _ hb'

end Rudin
