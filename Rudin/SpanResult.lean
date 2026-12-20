/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.SpanTight
public import Rudin.Cover12

@[expose] public section


/-!
Unconditional small and large ranges, individual progressions, and the
exact remaining finite question. All statements use integer starts and
an increasing progression. The gap count n is one less than the hit count.
-/
namespace Rudin.Span
open RudinABC Layers
variable {n N : ℕ} {a q : ℤ} {v : ℕ → ℕ}

theorem initial13 : Initial 13 := lift_initial before13 (by decide)

theorem maximum59 (hl : 6 ≤ N) (hn : N ≤ 59) : Qmax N = QZ N 24 1 :=
  Initial.maximum (k:=12) initial13 (by decide) hl (by rwa [show pos 12 = 57 by decide])

theorem scales58 (hl : 8 ≤ N) (hn : N ≤ 58) (hj : Jump N) (hq : 0 < q) :
    QZ N q a = Qmax N ↔ ∃ b : ℕ, 0 < b ∧ q = 24 * (b:ℤ)^2 ∧ a = (b:ℤ)^2 :=
  Initial.scales (k:=12) initial13 (by decide) hl (by rwa [show pos 12 = 57 by decide]) hj hq

theorem unique58 (hl : 8 ≤ N) (hn : N ≤ 58) (hj : Jump N) (hq : 0 < q)
    (hs : Squarefree (Int.gcd a q)) :
    QZ N q a = Qmax N ↔ q = 24 ∧ a = 1 :=
  (scales58 hl hn hj hq).trans (unscale hs)

theorem restrictions13 (r : Rival n q a v) :
    13 ≤ n ∧ n < 219 ∧ (n ≤ 20 → 24 ∣ q.natAbs) ∧ (n ≤ 34 → 2 ∣ q.natAbs) ∧
    (21 ≤ n → Big (8*q.natAbs)) := restrictions initial13 r

theorem onRange (hN : 6 ≤ N) (hq : 0 < q) (h : Range N q.natAbs) :
    QZ N q a ≤ QZ N 24 1 := restricted_bound initial13 hN hq (raw_range hq h)

theorem tiesRange (hN : 8 ≤ N) (hj : Jump N) (hq : 0 < q)
    (h : Range (N-1) q.natAbs) :
    QZ N q a = QZ N 24 1 ↔ ∃ b : ℕ, 0 < b ∧ q = 24 * (b:ℤ)^2 ∧ a = (b:ℤ)^2 :=
  restricted_scales initial13 hN hj hq (raw_range hq h)

theorem odd442 (hN : 6 ≤ N) (hu : N ≤ 442) (hq : 0 < q) (odd : Odd q.natAbs) :
    QZ N q a ≤ QZ N 24 1 := onRange hN hq (.inl ⟨hu,odd⟩)

theorem nonmultiple (hN : 6 ≤ N) (hq : 0 < q) (nd : ¬24 ∣ q.natAbs)
    (hsmall : q.natAbs < 5*10^22) :
    QZ N q a ≤ QZ N 24 1 ∧ (8 ≤ N → Jump N → QZ N q a < QZ N 24 1) :=
  outside initial13 hN hq nd (fun h => by have := h.1; omega)

theorem one_iff (d : ℕ) : Exact.check 13 d = true ↔ ∀ k, Exact.Fixed k (Nat.lcm d 24) :=
  Exact.check_iff (by decide) initial13

theorem individual13 (hN : 6 ≤ N) (hq : 0 < q)
    (pass : Exact.check 13 (effectiveStep q a) = true) :
    QZ N q a ≤ QZ N 24 1 ∧
    (8 ≤ N → Jump N → (QZ N q a = QZ N 24 1 ↔
      ∃ b : ℕ, 0 < b ∧ q = 24 * (b:ℤ)^2 ∧ a = (b:ℤ)^2)) :=
  Exact.individual (by decide) initial13 hN hq pass

/-- This equivalence has no additional premises. The Boolean on the
left has not been evaluated over the full range. -/
theorem remaining_iff : remainingFrom 13 = true ↔ Strong ∧ SuperStrong :=
  exact_reduction (by decide) initial13

theorem from_arithmetic (h1 : FirstTest) (h2 : SecondTest) :
    Strong ∧ SuperStrong ∧ AllScales :=
  let h := tight initial13 h1 h2
  ⟨strong_of_span h,super_of_span h,allScales_of_span h⟩

theorem replay13 (t : Certificates) (ok : t.replay 13 = true) :
    Strong ∧ SuperStrong ∧ AllScales :=
  let h := t.sound (by decide) initial13 ok
  ⟨strong_of_span h,super_of_span h,allScales_of_span h⟩

end Rudin.Span
