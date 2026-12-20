/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Cover10
public import Rudin.Residual

@[expose] public section


namespace Rudin
open RudinABC
variable {N : ℕ} {a q : ℤ}

theorem early42_bounded (hl : 6 ≤ N) (hu : N ≤ 42) (hq : 0 < q) (hb : q ≤ 10^660) :
    QZ N q a ≤ QZ N 24 1 :=
  Before.bound (k:=10) before11 (by decide) (by decide) (Or.inr hb) hl hu hq

theorem early42_scales (hl : 8 ≤ N) (hu : N ≤ 41) (hj : Jump N)
    (hq : 0 < q) (hb : q ≤ 10^660) :
    QZ N q a = QZ N 24 1 ↔ ∃ b : ℕ, 0 < b ∧ q = 24 * (b:ℤ)^2 ∧ a = (b:ℤ)^2 :=
  Before.scales (k:=10) before11 (by decide) (Or.inr hb) hl hu hj hq

theorem Profile.Comparison.early42 (hc : Profile.Comparison) (hl : 6 ≤ N) (hu : N ≤ 42) :
    Qmax N = QZ N 24 1 :=
  Before.maximum (k:=10) before11 (by decide) (by decide) hc hl hu

theorem Profile.Comparison.scales42 (hc : Profile.Comparison) (hl : 8 ≤ N)
    (hu : N ≤ 41) (hj : Jump N) (hq : 0 < q) :
    QZ N q a = Qmax N ↔ ∃ b : ℕ, 0 < b ∧ q = 24 * (b:ℤ)^2 ∧ a = (b:ℤ)^2 := by
  rw [hc.early42 (by omega) (by omega)]
  exact Before.scales (k:=10) before11 (by decide) (Or.inl hc) hl hu hj hq

theorem Profile.Comparison.super42 (hc : Profile.Comparison) (hl : 8 ≤ N)
    (hu : N ≤ 41) (hj : Jump N) (hq : 0 < q) (hs : Squarefree (Int.gcd a q)) :
    QZ N q a = Qmax N ↔ q = 24 ∧ a = 1 :=
  (hc.scales42 hl hu hj hq).trans (unscale hs)

theorem Profile.Comparison.left11 (hc : Profile.Comparison) :
    Test.remaining 11 = true ↔ Strong ∧ SuperStrong :=
  Test.residual_iff (by decide) before11 hc

theorem after11 (hc : Profile.Comparison) (ht : Test.remaining 11 = true) :
    Strong ∧ SuperStrong ∧ AllScales :=
  Test.residual_conclusion (by decide) before11 hc ht

end Rudin
