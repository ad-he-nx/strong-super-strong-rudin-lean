/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.SpanExact

@[expose] public section


/-! A single finite decision for a specified step. The class parameter
is the least common multiple of the primitive step and 24. Any
counterexample in that class can be taken at the class parameter itself.
The start is unrestricted. -/
namespace Rudin.Span.Exact
open RudinABC Test
set_option exponentiation.threshold 1000

def oneRow (s n : ℕ) :=
  if lower n ≤ s ∧ s ≤ upper n ∧ (21 ≤ n → 18 ≤ s.primeFactors.card) then
    Test.inspectStep n s
  else true

def check (j d : ℕ) : Bool := Test.scan (oneRow (Nat.lcm d 24)) j (219-j)

variable {j d s n : ℕ} {a q : ℤ} {v : ℕ → ℕ}

theorem rejects (t : Rival n s a v) (lo : 12 ≤ n) (hi : n < 219) (es : 8 ∣ s)
    (hf : FirstAt s n) (hs : n < slots s) {b : ℕ} (hb : 0 < b) (hb' : b < s)
    (ha : a = (b:ℤ)^2) : oneRow s n = false := by
  subst a
  have cn : Rival n s (↑(b^2):ℤ) v := by push_cast; exact t
  obtain ⟨cap,small,mid⟩ := short_step cn es lo hi
  have ub : s ≤ upper n := by
    unfold upper
    split
    next hx => exact small hx
    · omega
  have lb : lower n ≤ s := by
    unfold lower
    split
    · exact step_floor cn
    next hx =>
      refine max_le (mid (by omega)).1 ?_
      unfold Test.startAt
      split
      · have := step_floor cn; omega
      next h =>
        have hm := cn.mid_exponential (by omega)
        rw [Int.natAbs_natCast] at hm
        exact hm
  have card := t.five_columns
  have filt := t.pair_filter
  rw [Int.natAbs_natCast] at card filt
  have hm : 21 ≤ n → 18 ≤ s.primeFactors.card := fun h => (mid h).2
  rw [oneRow,ite_eq_left (And.intro lb (And.intro ub hm)),
    Test.inspectStep,ite_eq_left (And.intro card filt)]
  exact pair_reject t hf hs hb hb'

theorem fixed_of_check (hj : 12 ≤ j) (init : Initial j) (pass : check j d = true) :
    ∀ n, Fixed n (Nat.lcm d 24) := by
  intro n c same q a v eq r
  obtain ⟨k,b,u,_,_,hi,t⟩ := descend r
  rw [eq,same] at t
  obtain ⟨m,y,w,hm,hf,hs,hb,hb',t'⟩ := t.first_window
  rw [Int.natAbs_natCast] at hs hb'
  have lo : j ≤ m := le_of_not_gt fun h => init m t'.many h t'
  have es : 8 ∣ Nat.lcm d 24 := dvd_trans (by decide : 8 ∣ 24) (Nat.dvd_lcm_right _ _)
  have he := rejects t' (by omega) (by omega) es hf hs hb hb' rfl
  rw [check,Test.scan_iff] at pass
  exact Bool.false_ne_true (he.symm.trans (pass m lo (by omega)))

theorem check_iff (hj : 12 ≤ j) (init : Initial j) :
    check j d = true ↔ ∀ n, Fixed n (Nat.lcm d 24) := by
  refine ⟨fixed_of_check hj init,?_⟩
  intro h
  rw [check,Test.scan_iff]
  intro n hn _
  unfold oneRow Test.inspectStep
  split
  next b =>
    split
    · have hq := (low_step n).trans b.1
      refine pairRow_ok (by omega) ?_
      intro a v r
      have eq : Nat.lcm (Nat.lcm d 24) 24 = Nat.lcm d 24 :=
        Nat.dvd_antisymm (Nat.lcm_dvd dvd_rfl (Nat.dvd_lcm_right _ _)) (Nat.dvd_lcm_left _ _)
      exact h n _ eq (Int.natAbs_natCast _) r
    · rfl
  · rfl

theorem clear_of_check (hj : 12 ≤ j) (init : Initial j) (pass : check j d = true) :
    Clear n d :=
  fixed_of_check hj init pass _ _ rfl

/-- Only the primitive step of the supplied progression is tested. -/
theorem individual {N : ℕ} (hj : 12 ≤ j) (init : Initial j)
    (hN : 6 ≤ N) (hq : 0 < q) (pass : check j (effectiveStep q a) = true) :
    QZ N q a ≤ QZ N 24 1 ∧
    (8 ≤ N → Jump N → (QZ N q a = QZ N 24 1 ↔
      ∃ b : ℕ, 0 < b ∧ q = 24 * (b:ℤ)^2 ∧ a = (b:ℤ)^2)) :=
  ⟨local_bound hN hq (clear_of_check hj init pass),
    fun h jmp => local_scales h jmp hq (clear_of_check hj init pass)⟩

theorem class_upper (r : Rival n q a v) :
    20001 ≤ Nat.lcm q.natAbs 24 ∧ Nat.lcm q.natAbs 24 < 10^954 ∧
      (n < 28 → Nat.lcm q.natAbs 24 ≤ 10^660) := by
  obtain ⟨k,b,u,le,lo,hi,t⟩ := descend r
  have es : 8 ∣ Nat.lcm q.natAbs 24 := dvd_trans (by decide : 8 ∣ 24) (Nat.dvd_lcm_right _ _)
  have he := short_step t es lo hi
  exact ⟨step_floor t,he.1,fun h => he.2.1 (le.trans_lt h)⟩

end Rudin.Span.Exact
