/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Subspan

@[expose] public section


namespace Rudin
open RudinABC

variable {N k : ℕ} {a q : ℤ}

theorem count_next (N : ℕ) (q a : ℤ) : QZ (N+1) q a ≤ QZ N q a + 1 := by
  have hh : squareIndices (N+1) q a ⊆ insert N (squareIndices N q a) := by
    intro i hi
    rw [mem_squareIndices] at hi
    rw [Finset.mem_insert,mem_squareIndices]
    exact or_iff_not_imp_left.mpr fun h => ⟨by omega,hi.2⟩
  exact (Finset.card_le_card hh).trans (Finset.card_insert_le _ _)

namespace Before

theorem smaller (ht : Before (k+1)) (hu : k ≤ 300) (hc : Profile.Comparison ∨ q ≤ 10^660)
    {i : ℕ} (hi : 4 ≤ i) (hl : i ≤ k) :
    ∀ ⦃Q A v⦄, Q ≤ q → Rival i Q A v → False := by
  intro Q A v hd r
  apply ht i hi (by omega) r
  rcases hc with h|h
  · exact r.capped h
  · exact r.short_cap (hl.trans hu) (hd.trans h)

theorem bound (ht : Before (k+1)) (hk : 4 ≤ k) (hu : k ≤ 300)
    (hc : Profile.Comparison ∨ q ≤ 10^660)
    (hl : 6 ≤ N) (hn : N ≤ pos k+2) (hq : 0 < q) :
    QZ N q a ≤ QZ N 24 1 := by
  by_cases hh : N ≤ pos k
  · exact individual_bound hq hl (ht.smaller hu hc
      ((more_iff 3 N).mpr (by rw [show pos 3 = 5 by decide]; omega))
      (le_of_not_gt fun h => hh.not_gt ((more_iff k N).mp h)))
  by_contra! h
  have hh' : k < QZ N 24 1 := (more_iff k N).mpr (by omega)
  have he : k < QZ (pos k+1) q a := by
    rcases (show N = pos k+1 ∨ N = pos k+1+1 by omega) with he|he
    · rw [←he]; omega
    · have h₀ := count_next (pos k+1) q a
      rw [he] at h hh'
      omega
  obtain ⟨b,hb,rfl,rfl⟩ := (rigidity_bounded (ht.smaller hu hc hk le_rfl) hk le_rfl hq he).2
  exact h.ne (scaled_count N _ hb).symm

theorem scales (ht : Before (k+1)) (hu : k ≤ 300) (hc : Profile.Comparison ∨ q ≤ 10^660)
    (hl : 8 ≤ N) (hn : N ≤ pos k+1) (hj : Jump N) (hq : 0 < q) :
    QZ N q a = QZ N 24 1 ↔ ∃ b : ℕ, 0 < b ∧ q = 24 * (b:ℤ)^2 ∧ a = (b:ℤ)^2 := by
  constructor
  · intro he
    obtain ⟨i,rfl⟩ := (jump_iff N).mp hj
    have hi : 4 ≤ i := pos_strict.le_iff_le.mp (by rw [show pos 4=7 by decide]; omega)
    have hi' : i ≤ k := pos_strict.le_iff_le.mp (by omega)
    rw [reference_count] at he
    exact (rigidity_bounded (ht.smaller hu hc hi hi') hi le_rfl hq
      (by omega : i < QZ (pos i+1) q a)).2
  · rintro ⟨b,hb,rfl,rfl⟩
    exact scaled_count _ _ hb

theorem maximum (ht : Before (k+1)) (hk : 4 ≤ k) (hu : k ≤ 300)
    (hc : Profile.Comparison) (hl : 6 ≤ N) (hn : N ≤ pos k+2) :
    Qmax N = QZ N 24 1 := by
  obtain ⟨q,a,hq,he⟩ := attained N
  exact le_antisymm (he ▸ ht.bound hk hu (Or.inl hc) hl hn hq (a:=a))
    (le_Qmax _ _ (by decide : (0:ℤ)<24))

end Before
end Rudin
