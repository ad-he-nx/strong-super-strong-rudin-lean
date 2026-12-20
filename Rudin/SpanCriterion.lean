/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.SpanThree

@[expose] public section


/-!
A finite criterion, independent of the two external search programs.
It tests only multiples of 24 and generates possible first root pairs
from divisors of q times the first gap. Its range is much too large for
a direct run. The point of the equivalence is to specify precisely what
a faster certificate verifier must establish.
-/
namespace Rudin.Span
open RudinABC Test
set_option exponentiation.threshold 1000

def lower (n : ℕ) : ℕ :=
  if n < 21 then 20001 else max (4*10^23) (Test.startAt n)

def upper (n : ℕ) : ℕ :=
  if n < 28 then 10^660 else 10^954 - 1

def acceptRow (n t : ℕ) : Bool :=
  let q := 24*t
  if 5 ≤ columns q ∧ (21 ≤ n → 18 ≤ q.primeFactors.card) ∧
     (16*pos n < q → 2*n ≤ 2^columns q + 2*(pos n^2/q)) then
    pairRow n q
  else true

def start (n : ℕ) := (lower n + 23)/24
def finish (n : ℕ) := upper n/24 + 1
def checkLength (n : ℕ) := scan (acceptRow n) (start n) (finish n-start n)
def remainingFrom (j : ℕ) := scan checkLength j (219-j)

theorem low_step (n : ℕ) : 20001 ≤ lower n := by
  unfold lower
  split
  · exact le_rfl
  · exact le_trans (by decide : 20001 ≤ 4*10^23) (le_max_left _ _)

theorem necessary {j : ℕ} (hj : 4 ≤ j) (h : SpanLaw) : remainingFrom j = true := by
  rw [remainingFrom,scan_iff]
  intro n hn _
  rw [checkLength,scan_iff]
  intro t ht _
  have floor := low_step n
  unfold start at ht
  dsimp only [acceptRow]
  split
  · exact pairRow_ok (by omega) (fun _ _ r => h n (by omega) r)
  · rfl

theorem finite_witness {j n : ℕ} (hj : 12 ≤ j) (initial : Initial j)
    {q a : ℤ} {v : ℕ → ℕ} (r : Rival n q a v) :
    ∃ k t : ℕ, j ≤ k ∧ k ≤ n ∧ k < 219 ∧ q.natAbs ∣ 24*t ∧
      lower k ≤ 24*t ∧ 24*t ≤ upper k ∧ acceptRow k t = false := by
  obtain ⟨i,s,b,u,hi,_,hi',ds,es,rr⟩ := canonical_step r
  obtain ⟨k,c,w,hk,hf,hs,hb,hb',r'⟩ := rr.first_window
  rw [Int.natAbs_natCast] at hs hb'
  have hl : j ≤ k := by
    by_contra! h
    exact initial k r'.many h r'
  have cn : Rival k s (↑(c^2):ℤ) w := by push_cast; exact r'
  obtain ⟨cap,small,mid⟩ := short_step cn (dvd_trans (by decide : 8 ∣ 24) es) (by omega) (by omega)
  have ub : s ≤ upper k := by
    unfold upper
    split
    next hx => exact small hx
    · omega
  have lb : lower k ≤ s := by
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
  obtain ⟨t,rfl⟩ := es
  refine ⟨k,t,hl,by omega,by omega,ds,lb,ub,?_⟩
  have card := r'.five_columns
  have filt := r'.pair_filter
  rw [Int.natAbs_natCast] at card filt
  have hm : 21 ≤ k → 18 ≤ (24*t).primeFactors.card := fun h => (mid h).2
  dsimp only [acceptRow]
  rw [ite_eq_left (And.intro card (And.intro hm filt))]
  exact pair_reject r' hf hs hb hb'

theorem sufficient {j : ℕ} (hj : 12 ≤ j) (initial : Initial j)
    (ht : remainingFrom j = true) : SpanLaw := by
  intro n _ q a v r
  obtain ⟨k,t,hl,_,hu,_,lb,ub,fail⟩ := finite_witness hj initial r
  rw [remainingFrom,scan_iff] at ht
  have pass := ht k hl (by omega)
  rw [checkLength,scan_iff] at pass
  unfold start finish at pass
  exact Bool.false_ne_true (fail.symm.trans (pass t (by omega) (by omega)))

theorem exact_reduction {j : ℕ} (hj : 12 ≤ j) (initial : Initial j) :
    remainingFrom j = true ↔ Strong ∧ SuperStrong :=
  (Iff.intro (sufficient hj initial) (necessary (by omega))).trans span_iff

theorem criterion : remainingFrom 12 = true ↔ Strong ∧ SuperStrong :=
  exact_reduction le_rfl base

theorem from_check (ht : remainingFrom 12 = true) : Strong ∧ SuperStrong ∧ AllScales :=
  let e := sufficient le_rfl base ht
  ⟨strong_of_span e,super_of_span e,allScales_of_span e⟩

end Rudin.Span
