/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.EightKernel
public import Rudin.EarlyScales

@[expose] public section


namespace Rudin
open Elliptic RudinABC

theorem short_four : ShortExclusion 4 := fun _ _ _ r hc => no_eight eightTests r hc

theorem eight_bounded {q a : ℤ} (hq : 0 < q) (hl : q ≤ 10^660) :
    QZ 8 q a = Qmax 8 ↔ ∃ b : ℕ, 0 < b ∧ q = 24 * (b:ℤ)^2 ∧ a = (b:ℤ)^2 := by
  rw [early_maximum 8 (by decide) le_rfl]
  exact short_four.bounded (by decide) (by decide) hq hl

theorem super_eight_bounded {q a : ℤ} (hq : 0 < q) (hl : q ≤ 10^660)
    (hs : Squarefree (Int.gcd a q)) :
    QZ 8 q a = Qmax 8 ↔ q = 24 ∧ a = 1 :=
  (eight_bounded hq hl).trans (unscale hs)

theorem Profile.Comparison.eight (h : Profile.Comparison) {q a : ℤ} (hq : 0 < q) :
    QZ 8 q a = Qmax 8 ↔ ∃ b : ℕ, 0 < b ∧ q = 24 * (b:ℤ)^2 ∧ a = (b:ℤ)^2 := by
  rw [early_maximum 8 (by decide) le_rfl]
  exact short_four.scales h (by decide) hq

theorem Profile.Comparison.super_eight (h : Profile.Comparison) {q a : ℤ}
    (hq : 0 < q) (hs : Squarefree (Int.gcd a q)) :
    QZ 8 q a = Qmax 8 ↔ q = 24 ∧ a = 1 :=
  (h.eight hq).trans (unscale hs)

end Rudin
