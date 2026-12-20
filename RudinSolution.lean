module

public import Mathlib.Algebra.Group.Even
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Int.GCD
public import Mathlib.Data.Nat.Squarefree
public import Rudin.SpanTwentyOne

/-!
# Strong and super-strong Rudin for integer progressions

The reference progression is 1, 25, 49, 73, …. The first three theorems
give the maximum, all its equality cases at jumps and the squarefree
specialization on stated ranges. The fourth compares individual steps.
The last two isolate the finite arithmetic for unrestricted lengths.
No search result is asserted in either reduction.
-/

@[expose] public section

namespace RudinPalomar

/-- Number of square terms among qj + a for 0 ≤ j < N. Zero is a square. -/
noncomputable def count (N : ℕ) (q a : ℤ) : ℕ := by
  classical
  exact ((Finset.range N).filter fun j : ℕ => IsSquare (q * (j : ℤ) + a)).card

/-- The last term of the reference progression is a square. -/
def Jump (N : ℕ) : Prop := IsSquare (24 * (N : ℤ) - 23)

/-- The progression is the reference progression times a positive square. -/
def IsScale (q a : ℤ) : Prop :=
  ∃ b : ℕ, 0 < b ∧ q = 24 * (b : ℤ)^2 ∧ a = (b : ℤ)^2

/-- The reference count is an upper bound for every increasing progression. -/
def Strong : Prop :=
  ∀ (N : ℕ) (q a : ℤ), 6 ≤ N → 0 < q → count N q a ≤ count N 24 1

/-- At each jump from length eight, exactly the positive square multiples tie the reference. -/
def SuperStrong : Prop :=
  ∀ (N : ℕ) (q a : ℤ), 8 ≤ N → Jump N → 0 < q →
    (count N q a = count N 24 1 ↔ IsScale q a)

/-- Length at which the reference progression contains its (n + 1)-st square. -/
def jumpLength (n : ℕ) : ℕ := (3 * n + 1 + n % 2)^2 / 24 + 1

set_option exponentiation.threshold 1000

/-- No primitive progression in this finite range ties at one jump and
has the very same count at the next jump. Here b is the first square root. -/
def NoPlateau : Prop :=
  ¬ ∃ n s b : ℕ, 21 ≤ n ∧ n < 219 ∧ 24 ∣ s ∧
    469153525437627883933080 ≤ s ∧ s < 10^954 ∧
    18 ≤ s.primeFactors.card ∧ 0 < b ∧ 4*b < s ∧ s.Coprime (b^2) ∧
    count (jumpLength n) s ((b : ℤ)^2) = n+1 ∧
    count (jumpLength (n+1)) s ((b : ℤ)^2) = n+1

/-- A sufficient finite exclusion. The 21 ordered indices start at zero,
and the index numbered i is at most 90i. The start and step are coprime. -/
def WindowExclusion : Prop :=
  ∀ s a : ℕ, 24 ∣ s → (4*10^23 ≤ s ∧ 18 ≤ s.primeFactors.card) → s < 10^954 →
    0 < a → a < 2*s^2 → s.Coprime a →
    ∀ z : Fin 21 → ℕ, StrictMono z → z 0 = 0 → (∀ i, z i ≤ 90*i.val) →
    (∀ i, IsSquare (s*z i+a)) → False

private theorem toJump {N : ℕ} (hj : Jump N) : Rudin.Jump N := by
  have h : IsSquare (24 * ((N : ℤ) - 1) + 1) := by
    rw [show 24 * ((N : ℤ) - 1) + 1 = 24 * (N : ℤ) - 23 by omega]
    exact hj
  obtain ⟨i, hi⟩ := (Rudin.reference_hit _).mp h
  exact (Rudin.jump_iff N).mpr ⟨i, by omega⟩

private theorem conclusions
    (r : Rudin.Strong ∧ Rudin.SuperStrong ∧ Rudin.AllScales) : Strong ∧ SuperStrong := by
  constructor
  · intro N q a hN hq
    exact (Rudin.le_Qmax N a hq).trans_eq (r.1 N hN)
  · intro N q a hN hj hq
    change RudinABC.QZ N q a = RudinABC.QZ N 24 1 ↔ _
    rw [← r.1 N (by omega)]
    exact r.2.2 N q a hN (toJump hj) hq

/-- Strong form for lengths 6 through 157 and from 17877 onwards. -/
theorem strong_ranges (N : ℕ) (q a : ℤ) (hN : 6 ≤ N)
    (hr : N ≤ 157 ∨ 17877 ≤ N) (hq : 0 < q) :
    count N q a ≤ count N 24 1 := by
  exact (Rudin.le_Qmax N a hq).trans_eq
    (hr.elim (Rudin.Span.maximum157 hN) Rudin.Span.maximum)

/-- At jumps in the two stated ranges, equality holds exactly at the square multiples. -/
theorem superStrong_ranges (N : ℕ) (q a : ℤ) (hN : 8 ≤ N)
    (hr : N ≤ 156 ∨ 18096 ≤ N) (hj : Jump N) (hq : 0 < q) :
    count N q a = count N 24 1 ↔ IsScale q a := by
  change RudinABC.QZ N q a = RudinABC.QZ N 24 1 ↔ _
  rcases hr with h | h
  · rw [← Rudin.Span.maximum157 (N := N) (by omega) (by omega)]
    exact Rudin.Span.scales156 hN h (toJump hj) hq
  · rw [← Rudin.Span.maximum (N := N) (by omega)]
    exact Rudin.Span.scales h (toJump hj) hq

/-- With squarefree gcd the unique maximizing pair at these jumps is (24,1). -/
theorem unique_ranges (N : ℕ) (q a : ℤ) (hN : 8 ≤ N)
    (hr : N ≤ 156 ∨ 18096 ≤ N) (hj : Jump N) (hq : 0 < q)
    (hs : Squarefree (Int.gcd a q)) :
    count N q a = count N 24 1 ↔ q = 24 ∧ a = 1 := by
  change RudinABC.QZ N q a = RudinABC.QZ N 24 1 ↔ _
  rcases hr with h | h
  · rw [← Rudin.Span.maximum157 (N := N) (by omega) (by omega)]
    exact Rudin.Span.unique156 hN h (toJump hj) hq hs
  · rw [← Rudin.Span.maximum (N := N) (by omega)]
    exact Rudin.Span.unique h (toJump hj) hq hs

/-- Comparison for a single step at every length from six, under any
one of the three bounds. The equality criterion requires a jump from eight. -/
theorem moderate_step (N : ℕ) (q a : ℤ) (hN : 6 ≤ N) (hq : 0 < q)
    (h : q.natAbs.primeFactors.card ≤ 17 ∨
      q.natAbs < 469153525437627883933080 ∨ q.natAbs ≤ 16*(N-1)^10) :
    count N q a ≤ count N 24 1 ∧
    (8 ≤ N → Jump N → (count N q a = count N 24 1 ↔ IsScale q a)) := by
  have t := Rudin.Span.moderate_all (a := a) hN hq h
  exact ⟨t.1, fun l j => t.2 l (toJump j)⟩

/-- The 21-index exclusion is sufficient for both assertions at all lengths. -/
theorem window_suffices (h : WindowExclusion) : Strong ∧ SuperStrong := by
  exact conclusions (Rudin.Span.window_only h)

/-- The two assertions together are equivalent to absence of the bounded ties.
This theorem does not evaluate the finite criterion. -/
theorem finite_criterion : NoPlateau ↔ Strong ∧ SuperStrong := by
  constructor
  · intro h
    apply conclusions
    apply Rudin.Span.sharper_iff.mp
    rintro ⟨n, s, b, lo, floor, enough, f⟩
    have cap : s < 10^954 := by
      have u := f.cap
      unfold Rudin.Span.upper at u
      split at u
      · exact lt_of_le_of_lt u (by decide)
      · omega
    have h₁ := f.equal
    have h₂ := f.next
    rw [Rudin.Test.hits_eq] at h₁ h₂
    exact h ⟨n, s, b, lo, f.hi, f.step, floor, cap, enough.1, f.positive,
      f.first, f.primitive, h₁, h₂⟩
  · rintro ⟨_, rigid⟩ ⟨n, s, b, lo, _, _, floor, _, _, _, _, cop, tie, _⟩
    have hl : 8 ≤ jumpLength n := by
      change 8 ≤ Rudin.pos n + 1
      have h := Rudin.pos_strict.monotone (show 4 ≤ n by omega)
      rw [show Rudin.pos 4 = 7 by decide] at h
      omega
    have hj : Jump (jumpLength n) := by
      change IsSquare (24 * ((Rudin.pos n + 1 : ℕ) : ℤ) - 23)
      rw [show 24 * ((Rudin.pos n + 1 : ℕ) : ℤ) - 23 =
        24 * (Rudin.pos n : ℤ) + 1 by omega]
      exact (Rudin.reference_hit _).mpr ⟨n, rfl⟩
    have ref : count (jumpLength n) 24 1 = n+1 := Rudin.reference_count n
    obtain ⟨d, _, hs, hb⟩ :=
      (rigid _ s ((b : ℤ)^2) hl hj (by omega)).mp (tie.trans ref.symm)
    have es : s = 24 * d^2 := by exact_mod_cast hs
    have eb : b^2 = d^2 := by exact_mod_cast hb
    have dvd : d^2 ∣ Nat.gcd s (b^2) :=
      Nat.dvd_gcd (by rw [es]; exact dvd_mul_left _ _) (by rw [eb])
    rw [cop.gcd_eq_one] at dvd
    rw [Nat.eq_one_of_dvd_one dvd] at es
    omega

end RudinPalomar
