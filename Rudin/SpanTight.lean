/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.SpanRanges

@[expose] public section


/-! The two numerical checks with narrowed quantifiers. Only an
explicit root below the step needs to be considered in the short
range, and the translated start is bounded in the longer range. -/
namespace Rudin.Span
open RudinABC Layers
set_option exponentiation.threshold 1000

def FirstTest : Prop :=
  ∀ (n s b : ℕ), 13 ≤ n → n ≤ 20 → 24 ∣ s → 20001 ≤ s → s ≤ 10^660 →
    0 < b → b < s → s.Coprime (b^2) → Test.hits n s b ≤ n

def SecondTest : Prop :=
  ∀ s a : ℕ, 24 ∣ s → Big s → s < 10^954 → 0 < a → a < 2*s^2 → s.Coprime a →
    ∀ z : Fin 21 → ℕ, StrictMono z → z 0 = 0 → (∀ i, z i ≤ 90*i.val) →
    (∀ i, IsSquare (s*z i+a)) → False

theorem tight (init : Initial 13) (small : FirstTest) (mid : SecondTest) : SpanLaw := by
  intro n hn q a v r
  obtain ⟨k,s,c,u,_,_,hi,_,div,t⟩ := canonical_step r
  obtain ⟨j,b,w,le,_,_,hb,hb',t'⟩ := t.first_window
  rw [Int.natAbs_natCast] at hb'
  have nr : Rival j s (↑(b^2):ℤ) w := by push_cast; exact t'
  have lo : 13 ≤ j := le_of_not_gt fun h => init j nr.many h nr
  have dv := dvd_trans (by decide : 8 ∣ 24) div
  have cap := short_step nr dv (by omega) (by omega)
  by_cases early : j ≤ 20
  · have h := small j s b lo early div (step_floor nr) (cap.2.1 (by omega)) hb hb' (coprime nr)
    rw [Test.hits_eq] at h
    exact t'.many_hits.not_ge h
  obtain ⟨l,hl,tight⟩ := Search.anchored_prefix nr (by omega) (by omega)
  have ih (i : Fin 21) : w l ≤ w (l+i.val) := nr.le (by omega) (by omega)
  have size : w l < s := by
    have h := (nr.le (by omega : l ≤ j) le_rfl).trans nr.short
    have h' := pos_strict.monotone (show j ≤ 218 by omega)
    rw [show pos 218=17876 by decide] at h'
    have h₅ := step_floor nr
    omega
  have hstart : s*w l+b^2 < 2*s^2 := by
    have h₁ := Nat.mul_lt_mul_of_pos_left size (show 0 < s by omega)
    have h₂ := Nat.pow_lt_pow_left hb' (by decide : 2 ≠ 0)
    nlinarith only [h₁,h₂]
  let z (i : Fin 21) := w (l+i.val)-w l
  apply mid s (s*w l+b^2) div (cap.2.2 (by omega)) cap.1 (by positivity) hstart
    ((Nat.coprime_mul_left_add_right _ _ _).mpr (coprime nr)) z
  · intro i k lt
    have h₃ := nr.rise (l+i.val) (l+k.val) (by have := Fin.lt_def.mp lt; omega) (by omega)
    have h₄ := ih i
    unfold z
    omega
  · exact Nat.sub_self _
  · intro i
    exact tight _ (by omega)
  · intro i
    unfold z
    rw [←add_assoc,←mul_add,Nat.sub_add_cancel (ih i)]
    exact natural_hit nr (by omega)

end Rudin.Span
