/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.SpanBase
public import Pivot.MeanResult
public import Pivot.MiddleShort
public import Pivot.MiddleLarge
public import Pivot.DetFinal

@[expose] public section


/-! The two external arithmetic statements are isolated in the types
of the final theorems. None is added as an axiom. The large range
requires neither. The small-length result is proved in SpanBase. -/
namespace Rudin.Span
open RudinABC

theorem general (early : Inclusive) (test : RudinWindow.Default) :
    SpanLaw :=
  descend base (profiles early test RudinMean.averaged RudinMiddle.short
    RudinMiddle.large RudinDet.ps5)

theorem both (early : Inclusive) (test : RudinWindow.Default) :
    Strong ∧ SuperStrong ∧ AllScales :=
  let h := general early test
  ⟨strong_of_span h,super_of_span h,allScales_of_span h⟩

theorem sharp_spans (early : Inclusive) (test : RudinWindow.Default)
    {n : ℕ} {a q : ℤ} {v : ℕ → ℕ} (hn : 4 ≤ n) (hq : 0 < q)
    (c : Chain n q a v) (hs : v n ≤ pos n) :
    v n = pos n ∧ ∃ b : ℕ, 0 < b ∧ q = 24 * (b:ℤ)^2 ∧ a = (b:ℤ)^2 := by
  obtain ⟨b,g,Q,A,u,bp,gp,qp,co,h,he,ha,posEq⟩ := c.compress hq
  have ht := posEq n le_rfl
  have hu : u n ≤ pos n := (Nat.le_mul_of_pos_left _ gp).trans (ht.symm.trans_le hs)
  obtain ⟨rfl,rfl,hu'⟩ :=
    primitive_rigidity (fun r => general early test n hn r) hn h qp co hu
  have hp : 0 < pos n := by
    rw [←pos_zero]
    exact pos_strict (by omega)
  have heq : g = 1 := by
    by_contra ne
    have ge : 2 ≤ g := by omega
    rw [hu'] at ht
    have := Nat.mul_le_mul_right (pos n) ge
    omega
  subst g
  simp only [one_mul,hu'] at ht
  exact ⟨ht,b,bp,by simpa using he,by simpa using ha⟩

end Rudin.Span
