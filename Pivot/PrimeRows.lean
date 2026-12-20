module

public import Pivot.PrimeGram
public import Pivot.PrimeFactors
public import Mathlib.Algebra.Group.Even
public import Mathlib.Data.Nat.GCD.Basic

@[expose] public section

/-!
Boolean choices for every full prime power, including the two-part.
This is the prime-short variant of Kravatskiy's sign construction.
All subtractions representing differences of roots are natural.
-/

set_option autoImplicit false
noncomputable section
namespace RudinShort

theorem split_prime_power {p : ℕ} (hp : p.Prime) (e : ℕ) {u v : ℕ}
    (h : p^e ∣ u*v) : ∃ r s : ℕ, r+s=e ∧ p^r ∣ u ∧ p^s ∣ v := by
  induction e generalizing u v with
  | zero => exact ⟨0,0,rfl,by simp,by simp⟩
  | succ e ih =>
    have div : p ∣ u*v := (dvd_pow_self p (Nat.succ_ne_zero e)).trans h
    rcases hp.dvd_mul.mp div with left|right
    · obtain ⟨t,rfl⟩ := left
      rw [pow_succ',mul_assoc] at h
      obtain ⟨r,s,eqn,hr,hs⟩ := ih ((Nat.mul_dvd_mul_iff_left hp.pos).mp h)
      refine ⟨r+1,s,by omega,?_,hs⟩
      rw [pow_succ']
      exact Nat.mul_dvd_mul_left _ hr
    · obtain ⟨t,rfl⟩ := right
      rw [pow_succ',← mul_assoc u p t,mul_comm u p,mul_assoc] at h
      obtain ⟨r,s,eqn,hr,hs⟩ := ih ((Nat.mul_dvd_mul_iff_left hp.pos).mp h)
      refine ⟨r,s+1,by omega,hr,?_⟩
      rw [pow_succ']
      exact Nat.mul_dvd_mul_left _ hs

/-- The smaller prime power divides both factors and thus divides two.
No nonvanishing assumption on the smaller difference is needed. -/
theorem sign_choice {q p x y : ℕ} (hp : p ∈ q.primeFactors)
    (cop : q.Coprime x) (le : x ≤ y) (h : q ∣ (y-x)*(y+x)) :
    pp q p ∣ 2*(y-x) ∨ pp q p ∣ 2*(y+x) := by
  have dp : pp q p ∣ q := Nat.ordProj_dvd q p
  have small {d : ℕ} (dq : d ∣ pp q p) (da : d ∣ y-x) (db : d ∣ y+x) : d ∣ 2 := by
    have t := Nat.dvd_sub db da
    rw [show y+x-(y-x) = 2*x by omega] at t
    exact (Nat.Coprime.of_dvd_left (dq.trans dp) cop).dvd_of_dvd_mul_right t
  obtain ⟨r,s,e,dr,ds⟩ := split_prime_power (Nat.prime_of_mem_primeFactors hp)
    (q.factorization p) (dp.trans h)
  rcases le_total r s with rs|sr
  · right
    have d := small (Nat.pow_dvd_pow p (show r ≤ q.factorization p by omega)) dr
      ((Nat.pow_dvd_pow p rs).trans ds)
    unfold pp
    rw [← e,pow_add]
    exact Nat.mul_dvd_mul d ds
  · left
    have d := small (Nat.pow_dvd_pow p (show s ≤ q.factorization p by omega))
      ((Nat.pow_dvd_pow p sr).trans dr) ds
    unfold pp
    rw [← e,add_comm r s,pow_add]
    exact Nat.mul_dvd_mul d dr

def offset (u x : ℕ) (b : Bool) : ℕ := if b then x-u else x+u

theorem offset_sub {u x y : ℕ} (hx : u ≤ x) (hy : u ≤ y) (b : Bool) :
    2*offset u y b - 2*offset u x b = 2*(y-x) := by
  cases b <;> simp [offset] <;> omega

theorem offset_add {u x y : ℕ} (hx : u ≤ x) (hy : u ≤ y) {b c : Bool} (ne : b ≠ c) :
    2*offset u y c + 2*offset u x b = 2*(y+x) := by
  cases b <;> cases c <;> simp [offset] at * <;> omega

theorem mul_gap {x y n m q a : ℕ} (le : x ≤ y) (lt : n ≤ m)
    (hx : q*n+a = x^2) (hy : q*m+a = y^2) : (y-x)*(y+x) = q*(m-n) := by
  have first : (y-x)*(y+x) + x^2 = y^2 := by
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le le
    rw [Nat.add_sub_cancel_left]
    ring
  have second : q*(m-n) + x^2 = y^2 := by
    rw [← hx, ← hy, ← add_assoc, ← mul_add, Nat.sub_add_cancel lt]
  exact Nat.add_right_cancel (first.trans second.symm)

structure Row (K N q a : ℕ) where
  many : 2000 ≤ K
  width : N ≤ K^2
  step : 0 < q
  start : 0 < a
  cop : q.Coprime a
  n : Fin K → ℕ
  x : Fin K → ℕ
  mono : StrictMono n
  bound : ∀ i, n i < N
  hit : ∀ i, q*n i+a = x i ^ 2

namespace Row
variable {K N q a : ℕ} (r : Row K N q a)

def lo : Fin K := ⟨0, lt_of_lt_of_le (by decide : 0 < 2000) r.many⟩
def hi : Fin K := ⟨K-1, by have h := r.many; omega⟩

theorem positive (i : Fin K) : 0 < r.x i := by
  have h : 0 < r.x i ^ 2 := by
    rw [← r.hit i]
    exact r.start.trans_le (Nat.le_add_left _ _)
  exact Nat.pos_of_ne_zero fun e => by rw [e] at h; norm_num at h

theorem primitive (i : Fin K) : q.Coprime (r.x i) := by
  have h := (Nat.coprime_mul_left_add_right q a (r.n i)).mpr r.cop
  rw [r.hit i] at h
  exact (Nat.coprime_pow_right_iff (by decide : 0 < 2) q (r.x i)).mp h

theorem sorted : StrictMono r.x := by
  intro i j lt
  have e : r.x i ^ 2 < r.x j ^ 2 := by
    rw [← r.hit i, ← r.hit j]
    exact Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left (r.mono lt) r.step) a
  exact lt_of_not_ge fun h => e.not_ge (Nat.pow_le_pow_left h 2)

theorem below (i : Fin K) : r.lo ≤ i := Nat.zero_le i.val

theorem above (i : Fin K) : i ≤ r.hi := by
  change i.val ≤ K-1
  omega

theorem pair {i j : Fin K} (le : i ≤ j) :
    (r.x j-r.x i)*(r.x j+r.x i) = q*(r.n j-r.n i) :=
  mul_gap (r.sorted.monotone le) (r.mono.monotone le) (r.hit i) (r.hit j)

theorem range_sq {i j : Fin K} (le : i ≤ j) :
    (r.x j-r.x i)^2 ≤ q*N := by
  calc
    _ ≤ (r.x j-r.x i)*(r.x j+r.x i) := by
      rw [sq]
      exact Nat.mul_le_mul_left _ (by omega)
    _ = _ := r.pair le
    _ ≤ _ := Nat.mul_le_mul_left _ ((Nat.sub_le _ _).trans (r.bound j).le)

def chart : Chart K where
  S := q.primeFactors
  w := weight q
  bit p i := decide (pp q p ∣ 2*(r.x i-r.x r.lo))
  pos _ hp := weight_nonneg hp

theorem total : r.chart.total = Real.log (q:ℝ) := all_weights r.step

theorem adjusted {p : ℕ} (hp : p ∈ q.primeFactors) (i : Fin K) :
    pp q p ∣ 2*offset (r.x r.lo) (r.x i) (r.chart.bit p i) := by
  have le := r.below i
  have h : q ∣ (r.x i-r.x r.lo)*(r.x i+r.x r.lo) := by
    rw [r.pair le]
    exact dvd_mul_right _ _
  have alt := sign_choice hp (r.primitive r.lo) (r.sorted.monotone le) h
  by_cases d : pp q p ∣ 2*(r.x i-r.x r.lo)
  · simp [chart,offset,d]
  · simpa [chart,offset,d] using alt.resolve_left d

theorem agree {p : ℕ} (hp : p ∈ q.primeFactors) {i j : Fin K}
    (eqn : r.chart.bit p i = r.chart.bit p j) : pp q p ∣ 2*(r.x j-r.x i) := by
  have a1 := r.adjusted hp i
  have a2 := r.adjusted hp j
  rw [← eqn] at a2
  have h := Nat.dvd_sub a2 a1
  rw [offset_sub (r.sorted.monotone (r.below i)) (r.sorted.monotone (r.below j))] at h
  exact h

theorem differ {p : ℕ} (hp : p ∈ q.primeFactors) {i j : Fin K}
    (ne : r.chart.bit p i ≠ r.chart.bit p j) : pp q p ∣ 2*(r.x j+r.x i) := by
  have h := dvd_add (r.adjusted hp j) (r.adjusted hp i)
  rw [offset_add (r.sorted.monotone (r.below i)) (r.sorted.monotone (r.below j)) ne] at h
  exact h

theorem full_word {i j : Fin K} (eqn : ∀ p ∈ q.primeFactors, r.chart.bit p i = r.chart.bit p j) :
    q ∣ 2*(r.x j-r.x i) := by
  have prod : (∏ p ∈ q.primeFactors, pp q p) = q :=
    (Nat.prod_primeFactors_pow_factorization r.step.ne').symm
  have h := product_dvd q.primeFactors (Finset.Subset.refl _)
    (fun p hp => r.agree hp (eqn p hp))
  rwa [prod] at h

end Row
end RudinShort
