/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.SpanStrength

@[expose] public section


/-! A polynomial comparison for every original step and every jump.
See also Alexey Kravatskiy's strong-rudin.tex, Corollary (uniform),
for the weak comparison at (N-1)^10. -/
namespace Rudin.Span
open RudinABC Layers Finset
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
variable {n N : ℕ} {a q : ℤ} {v : ℕ → ℕ}

open RudinsConjecture RudinCompanion RudinShort in
theorem primorial_growth {r k : ℕ} (pos : 0 < r) (ct : 18+k ≤ r.primeFactors.card) :
    2*oddFloor*67^k ≤ r := by
  have prod : 2*oddFloor = ∏ p ∈ slab 0 67, p := by decide +kernel
  have lower := replacement (q:=r) (A:=0) (B:=67) (U:=r.primeFactors)
    (by decide) (Finset.Subset.refl _) (fun _ _ => Nat.zero_le _)
  rw [show (slab 0 67).card=18 by decide +kernel,all_weights pos,←prod] at lower
  have fp : 0 < 2*oddFloor := by decide
  have le : (18:ℝ)+k ≤ r.primeFactors.card := by exact_mod_cast ct
  have bd : Real.log (((2*oddFloor:ℕ):ℝ)*67^k) ≤ Real.log (r:ℝ) := by
    rw [Real.log_mul (by positivity) (by positivity),Real.log_pow]
    have u := mul_le_mul_of_nonneg_right
      (show (k:ℝ) ≤ (r.primeFactors.card:ℝ)-18 by linarith only [le])
      (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 67))
    norm_num only [Nat.cast_ofNat] at lower
    linarith only [lower,u]
  exact_mod_cast (Real.log_le_log_iff (by positivity) (by positivity)).mp bd

set_option maxHeartbeats 8000000 in
theorem growth_table : ∀ i : Fin 219, 22 ≤ i.val →
    16*(pos i.val)^10 < 2*oddFloor*67^(i.val-21) ∧
    8*oddFloor ≤ 2*oddFloor*67^(i.val-21) := by decide +kernel

theorem Initial.raw_counts (init : Initial 21) (r : Rival n q a v) :
    Enough n q.natAbs.primeFactors.card := by
  have he : (q.natAbs:ℤ) = q := Int.natAbs_of_nonneg (by have := r.step; omega)
  have he' : (a.natAbs:ℤ) = a := Int.natAbs_of_nonneg (by have := r.positive; omega)
  have nr : Rival n q.natAbs a.natAbs v := by rwa [he,he']
  exact init.all_counts nr

theorem Initial.growth (init : Initial 21) (r : Rival n q a v) :
    8*oddFloor ≤ q.natAbs ∧ 16*(pos n)^10 < q.natAbs := by
  obtain ⟨lo,hi,nec,_,floor⟩ := init.constraints r
  by_cases k : n=21
  · subst n
    have d := floor 8 (nec.2.2.2.1 (by decide)) ⟨3,rfl⟩
    exact ⟨d,lt_of_lt_of_le (by decide : 16*pos 21^10 < 8*oddFloor) d⟩
  have ct := (init.raw_counts r).2.1
  have l := primorial_growth (k:=n-21) (show 0<q.natAbs by have := r.step;omega)
    (by omega)
  have t := growth_table ⟨n,hi⟩ (by change 22 ≤ n;omega)
  exact ⟨t.2.trans l,t.1.trans_le l⟩

def Moderate (N d : ℕ) : Prop :=
  d.primeFactors.card ≤ 17 ∨ d < 8*oddFloor ∨ d ≤ 16*(N-1)^10

theorem Initial.clear_moderate (init : Initial 21) (hq : 0 < q)
    (h : Moderate N q.natAbs) (lt : N-1 ≤ pos n) : Clear n (effectiveStep q a) := by
  intro Q A w hd r
  have dv : Q.natAbs ∣ q.natAbs := by rw [hd];exact divides_effective q a
  have le := Nat.le_of_dvd (show 0<q.natAbs by omega) dv
  rcases h with l|l|l
  · have c := (init.raw_counts r).1
    have u := Finset.card_le_card (Nat.primeFactors_mono dv (by omega))
    omega
  · exact l.not_ge ((init.growth r).1.trans le)
  · have t := Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left lt 10)
    exact (init.growth r).2.not_ge ((le.trans l).trans t)

theorem Initial.moderate (init : Initial 21) (hN : 6 ≤ N) (hq : 0 < q)
    (h : Moderate N q.natAbs) :
    QZ N q a ≤ QZ N 24 1 ∧
    (8 ≤ N → Jump N → (QZ N q a = QZ N 24 1 ↔
      ∃ b : ℕ, 0 < b ∧ q = 24 * (b:ℤ)^2 ∧ a = (b:ℤ)^2)) := by
  constructor
  · have hl : N ≤ pos (QZ N 24 1) :=
      le_of_not_gt fun hlt => (lt_irrefl _) ((more_iff _ _).mpr hlt)
    exact local_bound hN hq (init.clear_moderate hq h (by omega))
  intro l j
  apply local_scales l j hq (init.clear_moderate hq h _)
  obtain ⟨i,rfl⟩ := (jump_iff N).mp j
  rw [reference_count,Nat.add_sub_cancel,Nat.add_sub_cancel]

end Rudin.Span
