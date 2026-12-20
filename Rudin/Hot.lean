/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.QuickTorsion

@[expose] public section


namespace Rudin.Elliptic.Pattern
variable (p : Pattern)

/-- A split certificate lets the kernel check each component independently. -/
theorem prepare {d g j L M : ℕ} {mods : List ℕ}
    (hf : Squarefree d) (hg : 0 < g) (he : p.base = (d:ℤ)*g^2)
    (h₁ : p.reducedBinaryTest mods = true) (h₂ : p.E.fastClean j = true)
    (h₃ : p.parentRoots d = true) (h₄ : decide (p.c ≤ 2048) && p.oddTest &&
      p.z₀.cover ⟨L,M,[],false⟩ = true) : p.Ready M := by
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h₄
  obtain ⟨⟨hc,ho⟩,ha⟩ := h₄
  exact ⟨⟨p.reducedBinary_sound h₁,p.E.fastClean_sound h₂⟩,hc,ho,p.parentRoots_sound hf hg he h₃,L,ha⟩

end Rudin.Elliptic.Pattern
