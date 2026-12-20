module

public import Pivot.MeanDefs
public import Pivot.Select

@[expose] public section

/-! Penultimate pivot for OddHits. Adapted from Select, BlockSelect and BlockHeight. -/
set_option autoImplicit false
noncomputable section
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open Real RudinPivot
open scoped Classical

namespace RudinMean

theorem penultimateOdd (n : Fin 5 → ℕ) (q a : ℕ) (hq : 0 < q) (ha : 0 < a)
    (cop : Nat.Coprime q a) (mono : StrictMono n) (hits : RudinWindow.OddHits q a n) :
    ∃ A : Data q (n 4 - n 0), Odd A.b ∧ 3*q < A.b^2 ∧
      A.D 0 = (n 3 : ℤ) - n 0 ∧ A.D 1 = (n 3 : ℤ) - n 1 ∧
      A.D 2 = (n 3 : ℤ) - n 2 ∧ A.D 3 = (n 3 : ℤ) - n 4 := by
  unfold RudinWindow.OddHits at hits
  choose x positive odd value using hits
  have primitive (i : Fin 5) : q.Coprime (x i) := by
    have h := (Nat.coprime_mul_left_add_right q a (n i)).mpr cop
    rw [value i] at h
    exact (Nat.coprime_pow_right_iff (by decide : 0 < 2) q (x i)).mp h
  have sorted : StrictMono x := by
    intro i j lt
    have h : x i ^ 2 < x j ^ 2 := by
      rw [← value i, ← value j]
      exact Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left (mono lt) hq) a
    exact lt_of_not_ge fun ge => h.not_ge (Nat.pow_le_pow_left ge 2)
  have intValue (i : Fin 5) : (q : ℤ) * (n i : ℤ) + (a : ℤ) = (x i : ℤ)^2 := by
    exact_mod_cast value i
  let p : Fin 5 := 3
  have top : (3 : Fin 5) ≤ p := le_rfl
  have parity : ¬ 2 ∣ x p := by obtain ⟨k,hk⟩ := odd p; omega
  have m3 : (x p).factorization 2 ≤ (x 3).factorization 2 := le_rfl
  have m4 : (x p).factorization 2 ≤ (x 4).factorization 2 := by
    rw [Nat.factorization_eq_zero_of_not_dvd parity]
    exact Nat.zero_le _
  let rest : Fin 4 → Fin 5 := p.succAbove
  have hr : StrictMono rest := Fin.strictMono_succAbove p
  let D (i : Fin 4) : ℤ := (n p : ℤ) - (n (rest i) : ℤ)
  have h01 := mono (show (0 : Fin 5) < 1 by decide)
  have h12 := mono (show (1 : Fin 5) < 2 by decide)
  have h23 := mono (show (2 : Fin 5) < 3 by decide)
  have h34 := mono (show (3 : Fin 5) < 4 by decide)
  have hp := mono.monotone top
  have size : 3*q < x p ^ 2 := by
    have h := Nat.mul_le_mul_left q (show 3 ≤ n p by omega)
    rw [Nat.mul_comm q 3] at h
    rw [← value p]
    omega
  have power := Selection.gap mono value p (primitive p) m3 m4
  refine ⟨{
    b := x p
    x := fun i => x (rest i)
    D := D
    wide := by omega
    step := hq
    pos := positive p
    sizes := by omega
    cop := primitive p
    parity := Selection.parity (b := x p) power
    roots := fun i => positive (rest i)
    eqn := ?_
    nz := ?_
    small := fun i => Selection.diameter mono p (rest i)
    distinct := ?_
    sep := ?_
    large := ?_
  }, odd p, size, rfl, rfl, rfl, rfl⟩
  · intro i
    rw [← intValue (rest i), ← intValue p]
    unfold D
    ring
  · intro i h
    have eqn : (n p : ℤ) = (n (rest i) : ℤ) := sub_eq_zero.mp h
    have same : n p = n (rest i) := by exact_mod_cast eqn
    exact Fin.ne_succAbove p i (mono.injective same)
  · intro i j h
    have eqn : n (rest i) = n (rest j) := by
      unfold D at h
      omega
    exact hr.injective (mono.injective eqn)
  · intro i j
    have e : D i - D j = (n (rest j) : ℤ) - (n (rest i) : ℤ) := by
      unfold D
      ring
    rw [e]
    exact Selection.diameter mono (rest j) (rest i)
  · intro i j ne
    have diff : rest i ≠ rest j := fun e => ne (hr.injective e)
    have sides : rest i ≤ p ∨ rest j ≤ p := by omega
    exact sides.imp (fun h => sorted.monotone h) (fun h => sorted.monotone h)

def gap (n : Fin 5 → ℕ) (i : Idx) : ℝ :=
  (n i.succ : ℝ) - (n i.castSucc : ℝ)

lemma gapPositive {n : Fin 5 → ℕ} (mono : StrictMono n) (i : Idx) : 0 < gap n i :=
  sub_pos.mpr (by exact_mod_cast mono (show i.castSucc < i.succ from Fin.castSucc_lt_succ))

def pivotLogs (a b c d : ℝ) := log (a+b+c) + log (b+c) + log c + log d

def pairLogs (a b c d : ℝ) :=
  log a + log (c+d) + (log (a+b) + log (b+c+d)) + (log (a+b+c+d) + log b)

def spanMean (a b c d : ℝ) := (a+2*b+2*c+d)/2

set_option maxHeartbeats 600000 in
lemma blockValues {q L : ℕ} (n : Fin 5 → ℕ) (mono : StrictMono n) (A : Data q L)
    (d0 : A.D 0 = (n 3 : ℤ) - n 0) (d1 : A.D 1 = (n 3 : ℤ) - n 1)
    (d2 : A.D 2 = (n 3 : ℤ) - n 2) (d3 : A.D 3 = (n 3 : ℤ) - n 4) :
    shape A ∧ A.logB = pivotLogs (gap n 0) (gap n 1) (gap n 2) (gap n 3) ∧
    A.logC = pairLogs (gap n 0) (gap n 1) (gap n 2) (gap n 3) ∧
    S A / 2 = spanMean (gap n 0) (gap n 1) (gap n 2) (gap n 3) := by
  let a := n 1 - n 0
  let b := n 2 - n 1
  let c := n 3 - n 2
  let d := n 4 - n 3
  have ha : 0 < a := Nat.sub_pos_of_lt (mono (by decide : (0:Fin 5) < 1))
  have hb : 0 < b := Nat.sub_pos_of_lt (mono (by decide : (1:Fin 5) < 2))
  have hc : 0 < c := Nat.sub_pos_of_lt (mono (by decide : (2:Fin 5) < 3))
  have hd : 0 < d := Nat.sub_pos_of_lt (mono (by decide : (3:Fin 5) < 4))
  have pat : shape A := by unfold shape; exact ⟨by omega,by omega,by omega,by omega⟩
  have len : S A / 2 = spanMean (gap n 0) (gap n 1) (gap n 2) (gap n 3) := by
    rw [S,d0,d1,d3]
    change _ = spanMean ((n 1:ℝ)-n 0) ((n 2:ℝ)-n 1) ((n 3:ℝ)-n 2) ((n 4:ℝ)-n 3)
    unfold spanMean
    push_cast
    ring
  refine ⟨pat,?_,?_,len⟩
  all_goals
    have ca : (a:ℝ) = gap n 0 := Nat.cast_sub (mono (by decide : (0:Fin 5)<1)).le
    have cb : (b:ℝ) = gap n 1 := Nat.cast_sub (mono (by decide : (1:Fin 5)<2)).le
    have cc : (c:ℝ) = gap n 2 := Nat.cast_sub (mono (by decide : (2:Fin 5)<3)).le
    have cd : (d:ℝ) = gap n 3 := Nat.cast_sub (mono (by decide : (3:Fin 5)<4)).le
  · have e0 : (A.D 0).natAbs = a+b+c := by omega
    have e1 : (A.D 1).natAbs = b+c := by clear e0; omega
    have e2 : (A.D 2).natAbs = c := by clear e0 e1; omega
    have e3 : (A.D 3).natAbs = d := by clear e0 e1 e2; omega
    simp only [Data.logB,fourSum,pivotLogs,e0,e1,e2,e3,Nat.cast_add,ca,cb,cc,cd]
  · have f01 : (A.D 1 - A.D 0).natAbs = a := by omega
    have f23 : (A.D 3 - A.D 2).natAbs = c+d := by clear f01; omega
    have f02 : (A.D 2 - A.D 0).natAbs = a+b := by clear f01 f23; omega
    have f13 : (A.D 3 - A.D 1).natAbs = b+c+d := by clear f01 f23 f02; omega
    have f03 : (A.D 3 - A.D 0).natAbs = a+b+c+d := by clear f01 f23 f02 f13; omega
    have f12 : (A.D 2 - A.D 1).natAbs = b := by clear f01 f23 f02 f13 f03; omega
    simp only [Data.logC,sixSum,pairLogs,f01,f23,f02,f13,f03,f12,Nat.cast_add,ca,cb,cc,cd]

end RudinMean
