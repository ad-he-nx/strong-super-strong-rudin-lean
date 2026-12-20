module

public import Pivot.MiddleMarks

@[expose] public section

/-! Odd q in Kravatskiy's sign argument. PT5's half-factors work also for doubled roots. -/
set_option autoImplicit false
noncomputable section
namespace RudinOddMiddle
open RudinShort

structure Marks (K R a : ℕ) where
  many : 22 ≤ K
  pos : 0 < R
  gt : 1 < R
  odd : Odd R
  start : 0 < a
  cop : R.Coprime a
  n : Fin K → ℕ
  x : Fin K → ℕ
  mono : StrictMono n
  thin : ∀ i, 8*n i < 3*K^2
  even : ∀ i, 2 ∣ x i
  hit : ∀ i, 4*R*n i+a = x i ^ 2

theorem buildAt {K q a : ℕ} (many : 22 ≤ K) (hq : 1 < q) (ha : 0 < a)
    (cp : q.Coprime a) (odd : Odd q) (n : Fin K → ℕ) (mono : StrictMono n)
    (thin : ∀ i, 8*n i < 3*K^2) (hits : ∀ i, IsSquare (q*n i+a)) :
    ∃ r : Marks K q (4*a), r.n = n := by
  have squares (i : Fin K) : ∃ x : ℕ, q*n i+a = x^2 :=
    IsSquare.exists_sq _ (hits i)
  choose x hx using squares
  have four : q.Coprime 4 :=
    (Nat.coprime_pow_right_iff (by decide : 0<2) q 2).mpr
      (Nat.coprime_two_right.mpr odd)
  refine ⟨⟨many,by omega,hq,odd,by omega,Nat.coprime_mul_iff_right.mpr ⟨four,cp⟩,
    n,fun i => 2*x i,mono,thin,fun i => dvd_mul_right _ _,?_⟩,rfl⟩
  intro i
  change 4*q*n i+4*a=(2*x i)^2
  rw [mul_pow, ← hx i]
  ring

theorem choice {p R x y : ℕ} (hp : p ∈ R.primeFactors)
    (cop : R.Coprime x) (low : x ≤ y) (ox : 2 ∣ x) (oy : 2 ∣ y)
    (div : 4*R ∣ (y-x)*(y+x)) :
    2*pp R p ∣ y-x ∨ 2*pp R p ∣ y+x := by
  obtain ⟨u,hu⟩ := ox
  obtain ⟨v,hv⟩ := oy
  let A := (y-x)/2
  let B := (y+x)/2
  have e : y-x = 2*A := by omega
  have f : y+x = 2*B := by omega
  have h : R ∣ A*B := by
    rw [e,f,show 2*A*(2*B)=4*(A*B) by ring] at div
    exact (Nat.mul_dvd_mul_iff_left (by decide : 0<4)).mp div
  have prime := Nat.prime_of_mem_primeFactors hp
  obtain ⟨r,s,poweq,da,db⟩ :=
    split_prime_power prime (R.factorization p) ((Nat.ordProj_dvd R p).trans h)
  rw [e,f]
  by_cases left : r=0
  · exact Or.inr (Nat.mul_dvd_mul_left 2 (by unfold pp; rwa [← poweq,left,zero_add]))
  by_cases right : s=0
  · exact Or.inl (Nat.mul_dvd_mul_left 2 (by unfold pp; rwa [← poweq,right,add_zero]))
  have cp := Nat.Coprime.of_dvd_left (Nat.dvd_of_mem_primeFactors hp) cop
  have d := Nat.dvd_sub ((dvd_pow_self p right).trans db) ((dvd_pow_self p left).trans da)
  rw [show B-A=x by omega] at d
  exact False.elim (prime.coprime_iff_not_dvd.mp cp d)

namespace Marks
variable {K R a : ℕ} (r : Marks K R a)

def lo : Fin K := ⟨0,by have := r.many; omega⟩
def hi : Fin K := ⟨K-1, by have := r.many; omega⟩

theorem positive (i : Fin K) : 0 < r.x i := by
  apply Nat.pos_of_ne_zero
  intro z
  have h := r.hit i
  have a0 := r.start
  rw [z,zero_pow (by decide : 2≠0)] at h
  omega

theorem primitive (i : Fin K) : R.Coprime (r.x i) := by
  have h := (Nat.coprime_mul_left_add_right R a (4*r.n i)).mpr r.cop
  rw [mul_left_comm,←mul_assoc 4 R,r.hit i] at h
  exact (Nat.coprime_pow_right_iff (by decide : 0 < 2) R (r.x i)).mp h

theorem sorted : StrictMono r.x := by
  intro i j lt
  have e : r.x i ^ 2 < r.x j ^ 2 := by
    rw [← r.hit i, ← r.hit j]
    exact Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left (r.mono lt)
      (Nat.mul_pos (by decide) r.pos)) a
  exact lt_of_not_ge fun h => e.not_ge (Nat.pow_le_pow_left h 2)

theorem below (i : Fin K) : r.lo ≤ i := Nat.zero_le i.val

theorem above (i : Fin K) : i ≤ r.hi := by
  change i.val ≤ K-1
  omega

theorem pair {i j : Fin K} (le : i ≤ j) :
    (r.x j-r.x i)*(r.x j+r.x i) = 4*R*(r.n j-r.n i) :=
  mul_gap (r.sorted.monotone le) (r.mono.monotone le) (r.hit i) (r.hit j)

def chart : Chart K where
  S := R.primeFactors
  w := weight R
  bit p i := decide (2*pp R p ∣ r.x i-r.x r.lo)
  pos _ hp := weight_nonneg hp

theorem total : r.chart.total = Real.log (R:ℝ) := all_weights r.pos

theorem sign {p : ℕ} (hp : p ∈ R.primeFactors) (i : Fin K) :
    2*pp R p ∣ offset (r.x r.lo) (r.x i) (r.chart.bit p i) := by
  have le := r.below i
  have h : 4*R ∣ (r.x i-r.x r.lo)*(r.x i+r.x r.lo) := by
    rw [r.pair le]
    exact dvd_mul_right _ _
  have alt := choice hp (r.primitive r.lo) (r.sorted.monotone le) (r.even _) (r.even _) h
  by_cases d : 2*pp R p ∣ r.x i-r.x r.lo
  · simp [chart,offset,d]
  · simpa [chart,offset,d] using alt.resolve_left d

theorem agree {p : ℕ} (hp : p ∈ R.primeFactors) {i j : Fin K}
    (e : r.chart.bit p i = r.chart.bit p j) : 2*pp R p ∣ r.x j-r.x i := by
  have a1 := r.sign hp i
  have a2 := r.sign hp j
  rw [← e] at a2
  have h := Nat.dvd_sub a2 a1
  have eqn := offset_sub (r.sorted.monotone (r.below i)) (r.sorted.monotone (r.below j))
    (r.chart.bit p i)
  rw [← Nat.mul_sub] at eqn
  rwa [Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) eqn] at h

theorem differ {p : ℕ} (hp : p ∈ R.primeFactors) {i j : Fin K}
    (ne : r.chart.bit p i ≠ r.chart.bit p j) : 2*pp R p ∣ r.x j+r.x i := by
  have h := dvd_add (r.sign hp j) (r.sign hp i)
  have eqn := offset_add (r.sorted.monotone (r.below i)) (r.sorted.monotone (r.below j)) ne
  rw [← Nat.mul_add] at eqn
  rwa [Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) eqn] at h

end Marks

end RudinOddMiddle
