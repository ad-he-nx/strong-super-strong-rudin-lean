/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Twelve
public import Rudin.StencilProof
public import Rudin.StepFamily

@[expose] public section


namespace Rudin
open RudinABC

def AllCandidates : Prop :=
  ∀ q ∈ Stencil.family, ∃ ms, Stencil.run q ms = true

theorem Rival.large_step {n : ℕ} {a q : ℤ} {v : ℕ → ℕ}
    (r : Rival n q a v) (ht : AllCandidates) : 20000 < q.natAbs := by
  by_contra! h
  have hp := r.five_columns
  have hq : 0 < q.natAbs := by have := r.step; omega
  have hm := Stencil.possible hq h hp
  obtain ⟨ms,hs⟩ := ht _ hm
  obtain ⟨k,b,w,_,hf,hl,hb,hb',r'⟩ := r.first_window
  have hu : 12 ≤ k := by
    by_contra! h'
    have h₀ : (20000:ℤ) ≤ 10^660 := le_trans (by decide : (20000:ℤ) ≤ 10^5)
      (pow_le_pow_right₀ (by norm_num) (by decide : 5 ≤ 660))
    exact before12 k r'.many h' r' (r'.short_cap (by omega) (by omega))
  rw [slots_eq hq,Stencil.size hm] at hl
  have he : (q.natAbs:ℤ) = q := Int.natAbs_of_nonneg (by have := r.step; omega)
  have hc : Rival k q.natAbs ((b:ℤ)^2) w := he.symm ▸ r'
  have hf' : FirstAt q.natAbs k := he.symm ▸ hf
  exact Stencil.reject hc hf' hb hb' hu hl hs

theorem sizes_bound (ht : AllCandidates) {N : ℕ} {q a : ℤ} (hN : 6 ≤ N)
    (hq : 0 < q) (hl : q ≤ 20000) : QZ N q a ≤ QZ N 24 1 := by
  apply individual_bound hq hN
  intro Q A u hd r
  have := r.large_step ht
  have := r.step
  omega

theorem sizes_jump (ht : AllCandidates) {N : ℕ} {q a : ℤ} (hN : 8 ≤ N) (hj : Jump N)
    (hq : 0 < q) (hl : q ≤ 20000) :
    QZ N q a = QZ N 24 1 ↔ ∃ b : ℕ, 0 < b ∧ q = 24 * (b:ℤ)^2 ∧ a = (b:ℤ)^2 := by
  constructor
  · intro he
    obtain ⟨i,rfl⟩ := (jump_iff N).mp hj
    have hi : 4 ≤ i := pos_strict.le_iff_le.mp (by rw [show pos 4=7 by decide]; omega)
    rw [reference_count] at he
    have h : ∀ ⦃Q A u⦄, Q ≤ q → Rival i Q A u → False := by
      intro Q A u hle r
      have := r.large_step ht
      have := r.step
      omega
    exact (rigidity_bounded h hi le_rfl hq (by omega : i < QZ (pos i+1) q a)).2
  · rintro ⟨b,hb,rfl,rfl⟩
    exact scaled_count _ _ hb

end Rudin
