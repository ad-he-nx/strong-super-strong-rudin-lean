/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
/- Portions adapted from @vincentkoc's Rudin Lean development.
Copyright (c) 2026 vincentkoc. See licenses/MIT-vincentkoc.txt.
Adapted for the present proof and the Lean 4.35 module system. -/
module

public import Mathlib.Data.Set.Card
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
Conditional transfer for the cyclic five-hit estimate. The two inputs
remain explicit arguments. The definitions and benchmark admissibility
are the frozen Formal Conjectures statements, with category tags omitted.
-/

set_option autoImplicit false

namespace RudinsConjecture

/-- $Q(N; q, a)$ is the number of perfect squares among the first $N$ terms of the arithmetic
progression $\{q n + a : 0 \le n < N\}$. -/
noncomputable abbrev Q (N q a : ℕ) : ℕ := {n : ℕ | n < N ∧ IsSquare (q * n + a)}.ncard

/-- A pair $(q, a)$ describes a *non-trivial* arithmetic progression if $q, a \ge 1$,
$\gcd(q, a) = 1$, and $(q, a) \neq (1, 1)$. -/
def IsNontrivial (q a : ℕ) : Prop :=
  1 ≤ q ∧ 1 ≤ a ∧ Nat.Coprime q a ∧ (q, a) ≠ (1, 1)

/-- $Q(N) = \max Q(N; q, a)$, the largest number of perfect squares occurring among the first
$N$ terms of any non-trivial arithmetic progression. The supremum is over a set of naturals that
is bounded above by $N$ (each progression has only $N$ terms), so it is attained. -/
noncomputable def Qmax (N : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ q a : ℕ, IsNontrivial q a ∧ Q N q a = m}

/-- Sanity check: the progression $24 n + 1$ is non-trivial. -/
theorem isNontrivial_24_1 : IsNontrivial 24 1 := by
  refine ⟨by norm_num, by norm_num, by decide, by decide⟩

end RudinsConjecture

noncomputable section
namespace RudinPivotTransfer
open RudinsConjecture

/-- The cyclic pivot estimate, specialized to target-admissible inputs. -/
def Pivot : Prop :=
  ∀ (n : Fin 5 → ℕ) (q a : ℕ), IsNontrivial q a → StrictMono n →
    (∀ i, IsSquare (q * n i + a)) →
    0.011595 * Real.log (q : ℝ) ≤
      7.725 * Real.log ((n 4 - n 0 : ℕ) : ℝ) + 8 +
        max 9 (Real.log (7 * ((n 4 - n 0 : ℕ) : ℝ)))

/-- Kravatskiy's computer-assisted small-step result, positive primitive case only. -/
def SmallStep : Prop :=
  ∀ (N q a : ℕ), 6 ≤ N → IsNontrivial q a → q ≤ 10 ^ 3135 →
    Q N q a ≤ Q N 24 1

-- From @vincentkoc, RudinCanonicalWindows.lean, 1b550b81, lines 7–44.
def canonicalRoot (j : ℕ) : ℕ := 3*j+1+j%2

theorem canonical_residue (j : ℕ) : canonicalRoot j ^ 2 ≡ 1 [MOD 24] := by
  have e : canonicalRoot j ≡ canonicalRoot (j%8) [MOD 24] := by
    have half : j%8%2=j%2 := Nat.mod_mod_of_dvd _ (by decide : 2∣8)
    apply Nat.modEq_iff_dvd.mpr
    refine ⟨-((j/8:ℕ):ℤ),?_⟩
    unfold canonicalRoot
    rw [half]
    push_cast
    have division := congrArg (fun t : ℕ => (t:ℤ)) (Nat.mod_add_div j 8)
    push_cast at division
    omega
  have finite : ∀ x : Fin 8, canonicalRoot x ^ 2 ≡ 1 [MOD 24] := by decide
  exact (e.pow 2).trans (finite ⟨j%8,Nat.mod_lt _ (by decide)⟩)

theorem canonical_four (N k : ℕ) (hN : 6*k^2 ≤ N) : 4*k ≤ Q N 24 1 := by
  let entry := fun j => (canonicalRoot j)^2 / 24
  let hits : Set ℕ := {i | i<N ∧ IsSquare (24*i+1)}
  have val (j : ℕ) : 24*entry j+1=(canonicalRoot j)^2 := by
    have rem : canonicalRoot j^2%24=1 := canonical_residue j
    have eqn := Nat.mod_add_div (canonicalRoot j^2) 24
    rw [rem] at eqn
    exact (Nat.add_comm _ _).trans eqn
  have img (j : ℕ) (hj : j ∈ (Finset.range (4*k) : Set ℕ)) : entry j ∈ hits := by
    have idx := Finset.mem_range.mp hj
    have rlt : canonicalRoot j < 12*k := by unfold canonicalRoot; omega
    have b := Nat.pow_lt_pow_left rlt (by decide : 2 ≠ 0)
    change entry j<N ∧ _
    exact ⟨by nlinarith only [val j,b,hN],canonicalRoot j,by simpa only [←sq] using val j⟩
  have inj : Set.InjOn entry (Finset.range (4*k) : Set ℕ) := by
    intro x _ y _ eqn
    have e := (val x).symm.trans ((congrArg (fun t : ℕ => 24*t+1) eqn).trans (val y))
    have same := (Nat.pow_left_inj (by decide : 2≠0)).mp e
    unfold canonicalRoot at same
    omega
  have finite : hits.Finite := (Set.finite_lt_nat N).subset fun _ h => h.1
  simpa only [Set.ncard_coe_finset,Finset.card_range] using Set.ncard_le_ncard_of_injOn entry img inj finite

-- Supremum argument from the local RudinConclusion and Explicit.
theorem score_bounded (N : ℕ) :
    BddAbove {m : ℕ | ∃ q a, IsNontrivial q a ∧ Q N q a = m} := by
  refine ⟨N,?_⟩
  rintro _ ⟨q,a,_,rfl⟩
  have sub : {i : ℕ | i<N ∧ IsSquare (q*i+a)} ⊆ (Finset.range N : Set ℕ) :=
    fun _ h => Finset.mem_range.mpr h.1
  simpa only [Set.ncard_coe_finset,Finset.card_range] using
    Set.ncard_le_ncard sub (Finset.range N).finite_toSet

theorem score_iff (N : ℕ) :
    Q N 24 1 = Qmax N ↔ ∀ q a, IsNontrivial q a → Q N q a ≤ Q N 24 1 := by
  have base : Q N 24 1 ∈ {m : ℕ | ∃ q a, IsNontrivial q a ∧ Q N q a = m} :=
    ⟨24,1,isNontrivial_24_1,rfl⟩
  constructor
  · intro e q a h
    rw [e]
    exact le_csSup (score_bounded N) ⟨q,a,h,rfl⟩
  · intro bound
    refine (le_csSup (score_bounded N) base).antisymm (csSup_le ⟨_,base⟩ ?_)
    rintro _ ⟨q,a,good,rfl⟩
    exact bound q a good

/-- Increasing enumeration of all hit indices, adapting the local Explicit.positions. -/
theorem positions {N q a K : ℕ} (hscore : Q N q a = K) :
    ∃ f : Fin K → ℕ, StrictMono f ∧ ∀ i, f i < N ∧ IsSquare (q * f i + a) := by
  classical
  let H := {i : ℕ | i < N ∧ IsSquare (q*i+a)}
  have hf : H.Finite := (Set.finite_lt_nat N).subset fun _ hi => hi.1
  let s := hf.toFinset
  have size : s.card = K := by
    rw [← hscore]
    change s.card = H.ncard
    rw [← Set.ncard_coe_finset, show (s : Set ℕ) = H from hf.coe_toFinset]
  refine ⟨s.orderEmbOfFin size, (s.orderEmbOfFin size).strictMono, ?_⟩
  intro i
  exact hf.mem_toFinset.mp (s.orderEmbOfFin_mem size i)

/-- Among every fourth mark there is a short block of four successive gaps.
Consecutive blocks share an endpoint. They have no gap in common. -/
theorem block {N K r : ℕ} (f : Fin K → ℕ) (bound : ∀ i, f i < N)
    (hr : 1 ≤ r) (last : 4*r < K) (length : N < 6*(r+1)^2) :
    ∃ j : ℕ, ∃ hj : j < r,
      f ⟨4*j+4, by omega⟩ ≤ f ⟨4*j, by omega⟩ + (6*r+18) := by
  let y (j : ℕ) (hj : j ≤ r) := f ⟨4*j, by omega⟩
  by_contra bad
  have step (j : ℕ) (hj : j < r) : y j hj.le + (6*r+18) < y (j+1) hj := by
    apply lt_of_not_ge
    intro short
    exact bad ⟨j, hj, short⟩
  have grow (j : ℕ) (hj : j ≤ r) : j * (6*r+18) ≤ y j hj := by
    revert hj
    induction j with
    | zero => intro hj; simp
    | succ j ih =>
      intro hj
      have lt : j < r := hj
      have one := step j lt
      have prior := ih lt.le
      rw [Nat.succ_mul]
      omega
  have tooLong : 6*(r+1)^2 ≤ r*(6*r+18) := by nlinarith only [hr]
  have upper : y r le_rfl < N := bound _
  exact length.not_ge ((tooLong.trans (grow r le_rfl)).trans upper.le)

theorem short_five {N q a K : ℕ} (hN : 6 ≤ N) (hscore : Q N q a = K)
    (strict : Q N 24 1 < K) :
    ∃ n : Fin 5 → ℕ, StrictMono n ∧ (∀ i, IsSquare (q * n i + a)) ∧
      n 4 < N ∧ n 4 - n 0 ≤ 6*((K-1)/4)+18 := by
  have four : 4 ≤ Q N 24 1 := canonical_four N 1 (by simpa using hN)
  let r := (K-1)/4
  have hr : 1 ≤ r := by unfold r; omega
  have last : 4*r < K := by unfold r; omega
  have top : K ≤ 4*(r+1) := by unfold r; omega
  have length : N < 6*(r+1)^2 := by
    apply lt_of_not_ge
    intro ge
    exact strict.not_ge (top.trans (canonical_four N (r+1) ge))
  obtain ⟨f,hf,hit⟩ := positions hscore
  obtain ⟨j,hj,close⟩ := block f (fun i => (hit i).1) hr last length
  let ix (i : Fin 5) : Fin K := ⟨4*j + i.val, by omega⟩
  have mono : StrictMono ix := by
    intro i k lt
    exact Nat.add_lt_add_left (show i.val < k.val from lt) (4*j)
  refine ⟨fun i => f (ix i), hf.comp mono, fun i => (hit (ix i)).2, (hit (ix 4)).1, ?_⟩
  have near : f (ix 4) ≤ f (ix 0) + (6*r+18) := close
  change f (ix 4) - f (ix 0) ≤ 6*r+18
  omega

/-- A power of two and a tangent bound supply all the logarithmic upper estimates. -/
theorem log_cap (b : ℕ) {x t : ℝ} (hx : 0 < x) (ht : 0 ≤ t)
    (h : x ≤ 2^b * (1+t)) : Real.log x ≤ (b : ℝ) * 0.694 + t := by
  have hy : 0 < 1+t := by linarith only [ht]
  have u := Real.log_le_log hx h
  rw [Real.log_mul (show (2:ℝ)^b ≠ 0 by positivity) hy.ne', Real.log_pow] at u
  have d : Real.log 2 ≤ 0.694 := by linarith only [Real.log_two_lt_d9]
  have m := mul_le_mul_of_nonneg_left d (Nat.cast_nonneg (α := ℝ) b)
  linarith only [u, m, Real.log_le_sub_one_of_pos hy]

theorem upper {q L : ℕ} (hL : 0 < L)
    (p : 0.011595 * Real.log (q : ℝ) ≤
         7.725 * Real.log (L : ℝ) + 8 + max 9 (Real.log (7 * (L : ℝ))))
    {t : ℝ} (ht : 0 ≤ t) (h : (L : ℝ) ≤ 4096*(1+t)) :
    0.011595 * Real.log (q : ℝ) ≤ 82.75 + 8.725*t := by
  have pos : 0 < (L : ℝ) := by positivity
  have d := log_cap 12 pos ht (by norm_num; linarith only [h])
  have e := log_cap 15 (show 0 < 7*(L : ℝ) by positivity) ht
    (by norm_num; linarith only [h,ht])
  simp only [Nat.cast_ofNat] at d e
  have m : max 9 (Real.log (7 * (L : ℝ))) ≤ 15 * 0.694 + t :=
    max_le (by linarith only [ht]) e
  linarith only [p,d,m]

/-- From 2^33 ≤ 10^10. There is no evaluation of a decimal logarithm. -/
theorem large_step {q : ℕ} (hq : 10 ^ 3135 < q) :
    83 < 0.011595 * Real.log (q : ℝ) := by
  have base := Real.log_le_log (show 0 < (2:ℝ)^33 by positivity)
    (show (2:ℝ)^33 ≤ 10^10 by norm_num)
  rw [Real.log_pow, Real.log_pow] at base
  norm_num only [Nat.cast_ofNat] at base
  have ten : 2.2869 < Real.log 10 := by linarith only [base, Real.log_two_gt_d9]
  have cast : ((10 ^ 3135 : ℕ) : ℝ) < (q : ℝ) := Nat.cast_lt.mpr hq
  rw [Nat.cast_pow, Nat.cast_ofNat] at cast
  have estimate := Real.log_le_log (show 0 < (10:ℝ)^3135 by positivity) cast.le
  rw [Real.log_pow] at estimate
  norm_num only [Nat.cast_ofNat] at estimate
  linarith only [estimate,ten]

theorem small_impossible {q K L : ℕ} (big : 10 ^ 3135 < q)
    (few : K < 2000) (hL : 0 < L) (short : L ≤ 6*((K-1)/4)+18)
    (p : 0.011595 * Real.log (q : ℝ) ≤
         7.725 * Real.log (L : ℝ) + 8 + max 9 (Real.log (7 * (L : ℝ)))) :
    False := by
  have bound : L ≤ 4096 := by
    clear big p
    omega
  have realBound : (L : ℝ) ≤ 4096 := by exact_mod_cast bound
  have up := upper hL p (t := 0) (by norm_num) (by simpa using realBound)
  linarith only [up, large_step big]

-- The same construction as @vincentkoc's canonical_four, stopping at a
-- general rank rather than a multiple of four.
theorem canonical_rank (N k : ℕ) (hN : 3*k^2 ≤ 8*N) : k ≤ Q N 24 1 := by
  let entry := fun j => (canonicalRoot j)^2 / 24
  let hits : Set ℕ := {i | i<N ∧ IsSquare (24*i+1)}
  have val (j : ℕ) : 24*entry j+1=(canonicalRoot j)^2 := by
    have rem : canonicalRoot j^2%24=1 := canonical_residue j
    have eqn := Nat.mod_add_div (canonicalRoot j^2) 24
    rw [rem] at eqn
    exact (Nat.add_comm _ _).trans eqn
  have img (j : ℕ) (hj : j ∈ (Finset.range k : Set ℕ)) : entry j ∈ hits := by
    have idx := Finset.mem_range.mp hj
    have rlt : canonicalRoot j < 3*k := by unfold canonicalRoot; omega
    have b := Nat.pow_lt_pow_left rlt (by decide : 2 ≠ 0)
    change entry j<N ∧ _
    exact ⟨by nlinarith only [val j,b,hN],canonicalRoot j,by simpa only [←sq] using val j⟩
  have inj : Set.InjOn entry (Finset.range k : Set ℕ) := by
    intro x _ y _ eqn
    have e := (val x).symm.trans ((congrArg (fun t : ℕ => 24*t+1) eqn).trans (val y))
    have same := (Nat.pow_left_inj (by decide : 2≠0)).mp e
    unfold canonicalRoot at same
    omega
  have finite : hits.Finite := (Set.finite_lt_nat N).subset fun _ h => h.1
  simpa only [Set.ncard_coe_finset,Finset.card_range] using Set.ncard_le_ncard_of_injOn entry img inj finite

end RudinPivotTransfer
end
