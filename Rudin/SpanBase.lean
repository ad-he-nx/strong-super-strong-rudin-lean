/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.SpanMean
public import Rudin.SpanTiny

@[expose] public section


/-! Discharge the initial arithmetic range without any upper bound on
the original step. The only tables used here are proved in Rudin.Twelve. -/
namespace Rudin.Span
open RudinABC

def Initial (k : ℕ) : Prop := ∀ n : ℕ, 4 ≤ n → n < k → Excluded n

set_option exponentiation.threshold 800 in
theorem lift_initial {k : ℕ} (ht : Before k) (hk : k ≤ 28) : Initial k := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro lo hi q a v r
    have hq : (q.natAbs:ℤ) = q := Int.natAbs_of_nonneg (by have := r.step; omega)
    have ha : (a.natAbs:ℤ) = a := Int.natAbs_of_nonneg (by have := r.positive; omega)
    have nr : Rival n q.natAbs a.natAbs v := by rwa [hq,ha]
    by_cases even : 2 ∣ q.natAbs
    · obtain ⟨s,u,es,t⟩ := eight_step nr even
      have hs := first_cap t es (by omega)
      exact ht n lo hi t (t.short_cap (by omega) (by exact_mod_cast hs))
    have odd := Nat.odd_iff.mpr (show q.natAbs % 2 = 1 by omega)
    by_cases z : n < 8
    · exact tiny_odd nr odd z
    exact no_odd nr (by omega) (fun j hj jn => ih j jn hj (by omega)) odd

theorem base : Base := lift_initial before12 (by decide)

variable {k N : ℕ} {a q : ℤ}

theorem Initial.maximum (ht : Initial (k+1)) (hk : 4 ≤ k)
    (hl : 6 ≤ N) (hn : N ≤ pos k+2) : Qmax N = QZ N 24 1 := by
  by_cases hh : N ≤ pos k
  · exact sharp_at hl (ht _ ((more_iff 3 N).mpr (by rw [show pos 3 = 5 by decide]; omega))
      (by have := mt (more_iff k N).mp (not_lt.mpr hh); omega))
  obtain ⟨q,a,hq,he⟩ := attained N
  refine le_antisymm ?_ (le_Qmax _ _ (by decide : (0:ℤ)<24))
  rw [←he]
  by_contra! h
  have hh' : k < QZ N 24 1 := (more_iff k N).mpr (by omega)
  have he' : k < QZ (pos k+1) q a := by
    rcases (show N = pos k+1 ∨ N = pos k+1+1 by omega) with e|e
    · rw [←e]; omega
    · have h₀ := count_next (pos k+1) q a
      rw [e] at h hh'
      omega
  obtain ⟨b,hb,rfl,rfl⟩ := (rigidity (ht k hk (by omega)) hk le_rfl hq he').2
  exact h.ne (scaled_count N _ hb).symm

theorem Initial.scales (ht : Initial (k+1)) (hk : 4 ≤ k)
    (hl : 8 ≤ N) (hn : N ≤ pos k+1) (hj : Jump N) (hq : 0 < q) :
    QZ N q a = Qmax N ↔ ∃ b : ℕ, 0 < b ∧ q = 24 * (b:ℤ)^2 ∧ a = (b:ℤ)^2 := by
  rw [ht.maximum hk (by omega : 6 ≤ N) (by omega)]
  constructor
  · intro he
    obtain ⟨i,rfl⟩ := (jump_iff N).mp hj
    have hi : 4 ≤ i := pos_strict.le_iff_le.mp (by rw [show pos 4=7 by decide]; omega)
    have hi' : i ≤ k := pos_strict.le_iff_le.mp (by omega)
    rw [reference_count] at he
    exact (rigidity (ht i hi (by omega)) hi le_rfl hq
      (by omega : i < QZ (pos i+1) q a)).2
  · rintro ⟨b,hb,rfl,rfl⟩
    exact scaled_count _ _ hb

theorem firstMaximum (hl : 6 ≤ N) (hn : N ≤ 53) : Qmax N = QZ N 24 1 :=
  Initial.maximum (k:=11) base (by decide) hl (by rwa [show pos 11 = 51 by decide])

theorem firstScales (hl : 8 ≤ N) (hn : N ≤ 52) (hj : Jump N) (hq : 0 < q) :
    QZ N q a = Qmax N ↔ ∃ b : ℕ, 0 < b ∧ q = 24 * (b:ℤ)^2 ∧ a = (b:ℤ)^2 :=
  Initial.scales (k:=11) base (by decide) hl (by rwa [show pos 11 = 51 by decide]) hj hq

theorem firstUnique (hl : 8 ≤ N) (hn : N ≤ 52) (hj : Jump N) (hq : 0 < q)
    (hs : Squarefree (Int.gcd a q)) :
    QZ N q a = Qmax N ↔ q = 24 ∧ a = 1 :=
  (firstScales hl hn hj hq).trans (unscale hs)

end Rudin.Span
