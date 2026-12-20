/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.SpanSupport

@[expose] public section


/-! Two useful all-step consequences of the restrictions. Equality is
always compared with the reference count until global sharpness has
been proved at the length in question. -/
namespace Rudin.Span
open RudinABC Layers
variable {N d : ℕ} {a q : ℤ}

def Range (N d : ℕ) : Prop :=
  (N ≤ 442 ∧ Odd d) ∨ (N ≤ 155 ∧ ¬24 ∣ d) ∨ (156 ≤ N ∧ ¬ Big (8*d)) ∨
    (¬24 ∣ d ∧ ¬ Big (8*d))

theorem restricted_bound (init : Initial 13) (hN : 6 ≤ N) (hq : 0 < q)
    (h : Range N (effectiveStep q a)) : QZ N q a ≤ QZ N 24 1 := by
  apply local_bound hN hq (safe_clear init _)
  have cut {k : ℕ} (u : N ≤ pos k) : QZ N 24 1 ≤ k :=
    le_of_not_gt fun h => u.not_gt ((more_iff k N).mp h)
  rcases h with ⟨len,odd⟩|⟨len,nd⟩|⟨len,light⟩|both
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨cut (by rwa [show pos 34=442 by decide]),odd⟩)))
  · exact Or.inr (Or.inr (Or.inl ⟨cut (by rwa [show pos 20=155 by decide]),nd⟩))
  · have lo : 21 ≤ QZ N 24 1 := (more_iff 20 N).mpr (by rw [show pos 20=155 by decide]; omega)
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨lo,light⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr both))))

theorem restricted_scales (init : Initial 13) (hN : 8 ≤ N) (hj : Jump N) (hq : 0 < q)
    (h : Range (N-1) (effectiveStep q a)) :
    QZ N q a = QZ N 24 1 ↔ ∃ b : ℕ, 0 < b ∧ q = 24 * (b:ℤ)^2 ∧ a = (b:ℤ)^2 := by
  apply local_scales hN hj hq (safe_clear init _)
  obtain ⟨k,rfl⟩ := (jump_iff N).mp hj
  rw [reference_count,Nat.add_sub_cancel]
  rw [Nat.add_sub_cancel] at h
  rcases h with ⟨len,odd⟩|⟨len,nd⟩|⟨len,light⟩|both
  · have le : k ≤ 34 := pos_strict.le_iff_le.mp (by rwa [show pos 34=442 by decide])
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨le,odd⟩)))
  · have le : k ≤ 20 := pos_strict.le_iff_le.mp (by rwa [show pos 20=155 by decide])
    exact Or.inr (Or.inr (Or.inl ⟨le,nd⟩))
  · have lo : 21 ≤ k := pos_strict.lt_iff_lt.mp (by rw [show pos 20=155 by decide]; omega : pos 20 < pos k)
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨lo,light⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr both))))

theorem divides_effective (q a : ℤ) : effectiveStep q a ∣ q.natAbs :=
  ⟨Int.gcd a q,(Nat.div_mul_cancel (show Int.gcd a q ∣ q.natAbs from Nat.gcd_dvd_right _ _)).symm⟩

theorem raw_range (hq : 0 < q) (h : Range N q.natAbs) : Range N (effectiveStep q a) := by
  have dv := divides_effective q a
  have pass : ¬ Big (8*q.natAbs) → ¬ Big (8*effectiveStep q a) :=
    fun l b => l (big_mono b (Nat.mul_dvd_mul_left _ dv) (by omega))
  rcases h with ⟨len,odd⟩|⟨len,nd⟩|⟨len,light⟩|⟨nd,light⟩
  · exact Or.inl ⟨len,Nat.coprime_two_left.mp ((Nat.coprime_two_left.mpr odd).of_dvd_right dv)⟩
  · exact Or.inr (Or.inl ⟨len,fun e => nd (dvd_trans e dv)⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨len,pass light⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨fun e => nd (dvd_trans e dv),pass light⟩))

theorem outside (init : Initial 13) (hN : 6 ≤ N) (hq : 0 < q) (nd : ¬24 ∣ q.natAbs)
    (light : ¬Big (8*q.natAbs)) :
    QZ N q a ≤ QZ N 24 1 ∧ (8 ≤ N → Jump N → QZ N q a < QZ N 24 1) := by
  have h (u : ℕ) : Range u (effectiveStep q a) :=
    raw_range hq (Or.inr (Or.inr (Or.inr ⟨nd,light⟩)))
  have cmp := restricted_bound init hN hq (h N)
  refine ⟨cmp,fun hn hj => lt_of_le_of_ne cmp ?_⟩
  intro eq
  obtain ⟨b,hb,rfl,rfl⟩ := (restricted_scales init hn hj hq (h _)).mp eq
  apply nd
  rw [Int.natAbs_mul]
  exact dvd_mul_right _ _

end Rudin.Span
