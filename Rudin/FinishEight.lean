/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.PairReady

@[expose] public section


namespace Rudin.Elliptic

def EightTests : Prop :=
  e124.kills 1 7 56 = true ∧ e124.kills 1 (-3) 56 = true ∧ e125.kills 1 7 72 = true

theorem no_eight (h : EightTests) {q a : ℤ} {v : ℕ → ℕ}
    (r : Rival 4 q a v) (hc : Capped 4 q a v) : False := by
  obtain ⟨h₁,h₂,h₃⟩ := h
  have hq : 0 < q := by have := r.step; omega
  have hu := r.short
  rw [show pos 4 = 7 by decide] at hu
  obtain ⟨h₄,hm⟩ := r.five_candidates hq hu
  have h₀ := r.start
  simp [fiveList] at hm
  rcases hm with ⟨hx,hy,hz⟩|⟨hx,hy,hz⟩|⟨hx,hy,hz⟩|⟨hx,hy,hz⟩|⟨hx,hy,hz⟩|⟨hx,hy,hz⟩
  · have o : Occurs 4 v e124 0 (1) := by
      refine ⟨by decide,by decide,⟨1,by decide,?_⟩,⟨2,by decide,?_⟩,⟨3,by decide,?_⟩⟩ <;>
        simp only [e124] <;> omega
    exact o.ban_fifth r hc ready124 h₁ ⟨4,by decide,by omega⟩
  · have o : Occurs 4 v e125 0 (1) := by
      refine ⟨by decide,by decide,⟨1,by decide,?_⟩,⟨2,by decide,?_⟩,⟨3,by decide,?_⟩⟩ <;>
        simp only [e125] <;> omega
    exact o.ban_fifth r hc ready125 h₃ ⟨4,by decide,by omega⟩
  · have o : Occurs 4 v e124 3 (-1) := by
      refine ⟨by decide,by decide,⟨2,by decide,?_⟩,⟨1,by decide,?_⟩,⟨0,by decide,?_⟩⟩ <;>
        simp only [e124] <;> omega
    exact o.ban_fifth r hc ready124 (e124.reverse_kills h₂) ⟨4,by decide,by omega⟩
  · have o : Occurs 4 v e125 4 (-1) := by
      refine ⟨by decide,by decide,⟨3,by decide,?_⟩,⟨2,by decide,?_⟩,⟨1,by decide,?_⟩⟩ <;>
        simp only [e125] <;> omega
    exact o.ban_fifth r hc ready125 (e125.reverse_kills h₃) ⟨0,by decide,by omega⟩
  · have o : Occurs 4 v e124 1 (1) := by
      refine ⟨by decide,by decide,⟨2,by decide,?_⟩,⟨3,by decide,?_⟩,⟨4,by decide,?_⟩⟩ <;>
        simp only [e124] <;> omega
    exact o.ban_fifth r hc ready124 h₂ ⟨0,by decide,by omega⟩
  · have o : Occurs 4 v e124 4 (-1) := by
      refine ⟨by decide,by decide,⟨3,by decide,?_⟩,⟨2,by decide,?_⟩,⟨1,by decide,?_⟩⟩ <;>
        simp only [e124] <;> omega
    exact o.ban_fifth r hc ready124 (e124.reverse_kills h₁) ⟨0,by decide,by omega⟩

end Rudin.Elliptic
