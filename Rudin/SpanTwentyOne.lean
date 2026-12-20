/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.SpanAssembly
public import Rudin.SpanGrowth
public import Rudin.SpanSmith

@[expose] public section


/-!
Results through twenty-one hits. The remaining unrestricted search
is isolated in one finite statement, or one Boolean certificate check.
-/
namespace Rudin.Span
open RudinABC Layers
variable {n N : ℕ} {a q : ℤ} {v : ℕ → ℕ}

theorem firstComplete : FirstTest := initial21.first_test

theorem maximum157 (hl : 6 ≤ N) (hn : N ≤ 157) : Qmax N = QZ N 24 1 :=
  Initial.maximum (k:=20) initial21 (by decide) hl (by rwa [show pos 20 = 155 by decide])

theorem upstream157 (hl : 6 ≤ N) (hn : N ≤ 157) :
    RudinsConjecture.Q N 24 1 = RudinsConjecture.Qmax N :=
  (integer_iff hl).mpr (maximum157 hl hn)

theorem scales156 (hl : 8 ≤ N) (hn : N ≤ 156) (hj : Jump N) (hq : 0 < q) :
    QZ N q a = Qmax N ↔ ∃ b : ℕ, 0 < b ∧ q = 24 * (b:ℤ)^2 ∧ a = (b:ℤ)^2 :=
  Initial.scales (k:=20) initial21 (by decide) hl (by rwa [show pos 20 = 155 by decide]) hj hq

theorem unique156 (hl : 8 ≤ N) (hn : N ≤ 156) (hj : Jump N) (hq : 0 < q)
    (hs : Squarefree (Int.gcd a q)) :
    QZ N q a = Qmax N ↔ q = 24 ∧ a = 1 :=
  (scales156 hl hn hj hq).trans (unscale hs)

theorem open_jumps (hj : Jump N) (lo : 156 < N) (hi : N < 18096) :
    177 ≤ N ∧ N ≤ 17877 := by
  obtain ⟨i,rfl⟩ := (jump_iff N).mp hj
  have h₁ : 20 < i := pos_strict.lt_iff_lt.mp (by rw [show pos 20=155 by decide]; omega)
  have l := pos_strict.monotone (by omega : 21 ≤ i)
  rw [show pos 21=176 by decide] at l
  exact ⟨by omega,(jump_interval ((jump_iff _).mpr ⟨i,rfl⟩) (by omega) hi).2⟩

theorem constraints21 (r : Rival n q a v) :
    21 ≤ n ∧ n < 219 ∧ Blocks.Necessary n q.natAbs ∧ 17 ≤ (oddSupport q.natAbs).card ∧
    ∀ d : ℕ, d ∣ q.natAbs → (∃ i : ℕ, d = 2^i) → d * oddFloor ≤ q.natAbs :=
  initial21.constraints r

theorem verified_step (hl : 6 ≤ N) (hq : 0 < q) (h : Within N q.natAbs) :
    QZ N q a ≤ QZ N 24 1 ∧
    (8 ≤ N → Jump N → (QZ N q a = QZ N 24 1 ↔
      ∃ b : ℕ, 0 < b ∧ q = 24 * (b:ℤ)^2 ∧ a = (b:ℤ)^2)) :=
  initial21.comparison hl hq h

theorem verified_jump (hl : 8 ≤ N) (hj : Jump N) (hq : 0 < q)
    (h : Within (N-1) q.natAbs) :
    QZ N q a = QZ N 24 1 ↔ ∃ b : ℕ, 0 < b ∧ q = 24 * (b:ℤ)^2 ∧ a = (b:ℤ)^2 :=
  initial21.at_jump hl hj hq h

theorem low_support (hl : 6 ≤ N) (hq : 0 < q)
    (h : q < 58644190679703485491635 ∨ (oddSupport q.natAbs).card < 17) :
    QZ N q a ≤ QZ N 24 1 ∧
    (8 ≤ N → Jump N → (QZ N q a = QZ N 24 1 ↔
      ∃ b : ℕ, 0 < b ∧ q = 24 * (b:ℤ)^2 ∧ a = (b:ℤ)^2)) :=
  verified_step hl hq (within_light (by unfold oddFloor; omega))

theorem coprime_six (hl : 6 ≤ N) (hq : 0 < q) (cp : q.natAbs.Coprime 6) :
    QZ N q a ≤ QZ N 24 1 ∧ (8 ≤ N → Jump N → QZ N q a < QZ N 24 1) := by
  have h := verified_step (a:=a) hl hq (within_six cp)
  refine ⟨h.1,fun k j => lt_of_le_of_ne h.1 ?_⟩
  intro eq
  obtain ⟨b,hb,rfl,rfl⟩ := (h.2 k j).mp eq
  have dv : 2 ∣ (24*(b:ℤ)^2).natAbs := by
    rw [Int.natAbs_mul]
    exact dvd_mul_of_dvd_left (by decide) _
  have := Nat.dvd_gcd dv (by decide : 2 ∣ 6)
  rw [cp.gcd_eq_one] at this
  omega

theorem window_only (mid : SecondTest) : Strong ∧ SuperStrong ∧ AllScales :=
  initial21.window mid

theorem checked_window (w : Table) (ok : replayWindow w = true) :
    Strong ∧ SuperStrong ∧ AllScales :=
  initial21.window_replay w ok

theorem exact21 : remainingFrom 21 = true ↔ Strong ∧ SuperStrong :=
  exact_reduction (by decide) initial21

theorem last_tie_iff :
    (¬ ∃ j s b, 21 ≤ j ∧ 8*oddFloor ≤ s ∧ Flat j s b) ↔
      Strong ∧ SuperStrong ∧ AllScales := by
  rw [←no_flat_iff]
  constructor
  · rintro h ⟨j,s,b,f⟩
    have e := initial21.flat f
    exact h ⟨j,s,b,e.1,e.2.2.1,f⟩
  · rintro h ⟨j,s,b,_,_,f⟩
    exact h ⟨j,s,b,f⟩

theorem final_count_iff :
    (¬ ∃ j s b, 21 ≤ j ∧ 8*oddFloor ≤ s ∧ j+1 ≤ s.primeFactors.card+4 ∧ Flat j s b) ↔
      Strong ∧ SuperStrong ∧ AllScales :=
  initial21.count_iff

theorem narrow_window (mid : Narrow) : Strong ∧ SuperStrong ∧ AllScales :=
  initial21.narrow mid

theorem from_decisions (data : Array ℕ) (valid : Bitmap.Arithmetic data)
    (ok : Reverse.allBranches (Bitmap.board data) = true) :
    Strong ∧ SuperStrong ∧ AllScales :=
  Bitmap.rule initial21 valid ok

theorem replay_decisions (data : Array ℕ) (w : Table)
    (cover : Bitmap.covers data (Wheel.compile middleRange (lookup w)) = true)
    (ok : Reverse.allBranches (Bitmap.board data) = true) :
    Strong ∧ SuperStrong ∧ AllScales :=
  Bitmap.rule initial21 (Bitmap.certificates cover) ok

theorem support_all (r : Rival n q a v) :
    18 ≤ q.natAbs.primeFactors.card ∧ n+1 ≤ q.natAbs.primeFactors.card+4 ∧
    (24 ≤ n → n+1 ≤ q.natAbs.primeFactors.card+3) :=
  initial21.raw_counts r

theorem sharper_iff :
    (¬ ∃ j s b, 21 ≤ j ∧ 8*oddFloor ≤ s ∧ Enough j s.primeFactors.card ∧ Flat j s b) ↔
      Strong ∧ SuperStrong ∧ AllScales :=
  initial21.sharper

theorem growth_all (r : Rival n q a v) :
    8*oddFloor ≤ q.natAbs ∧ 16*(pos n)^10 < q.natAbs :=
  initial21.growth r

theorem moderate_all (hl : 6 ≤ N) (hq : 0 < q)
    (h : q.natAbs.primeFactors.card ≤ 17 ∨
      q.natAbs < 469153525437627883933080 ∨ q.natAbs ≤ 16*(N-1)^10) :
    QZ N q a ≤ QZ N 24 1 ∧
    (8 ≤ N → Jump N → (QZ N q a = QZ N 24 1 ↔
      ∃ b : ℕ, 0 < b ∧ q = 24 * (b:ℤ)^2 ∧ a = (b:ℤ)^2)) :=
  initial21.moderate hl hq h

theorem at_support (hl : 6 ≤ N) (hq : 0 < q)
    (h : 25 ≤ QZ N 24 1) (u : q.natAbs.primeFactors.card+3 < QZ N 24 1) :
    QZ N q a ≤ QZ N 24 1 ∧
    (8 ≤ N → Jump N → (QZ N q a = QZ N 24 1 ↔
      ∃ b : ℕ, 0 < b ∧ q = 24 * (b:ℤ)^2 ∧ a = (b:ℤ)^2)) := by
  have clear (k : ℕ) (lo : QZ N 24 1 ≤ k+1) : Clear k (effectiveStep q a) := by
    intro Q A w hd r
    have d : Q.natAbs ∣ q.natAbs := by rw [hd];exact divides_effective q a
    have le := Finset.card_le_card (Nat.primeFactors_mono d (by omega))
    have low := (support_all r).2.2 (by omega)
    omega
  exact ⟨local_bound hl hq (clear _ (by omega)),
    fun l j => local_scales l j hq (clear _ (by omega))⟩

end Rudin.Span
