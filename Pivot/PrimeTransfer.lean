module

public import Pivot.PivotTransfer
public import Pivot.PrimeWords
public import Mathlib.Data.Nat.Log

@[expose] public section

/-!
The all-length comparison using the five-hit bound and the external
small-step comparison. The large-hit contradiction uses the actual q
and a. No induction on N or normalization of the step is needed.
-/

set_option autoImplicit false
noncomputable section
namespace RudinShort
open RudinsConjecture RudinPivotTransfer

def Bound (q L : ℕ) : Prop :=
  0.011595 * Real.log (q : ℝ) ≤
    7.725 * Real.log (L : ℝ) + 8 + max 9 (Real.log (7 * (L : ℝ)))

theorem linear_cap {q K L : ℕ} (hL : 0 < L) (small : L ≤ 2*K)
    (many : 2000 ≤ K) (b : Bound q L) : Real.log (q:ℝ) ≤ 4*((K:ℝ)-1) := by
  have lb : (L:ℝ) ≤ 2*(K:ℝ) := by exact_mod_cast small
  have kb : (2000:ℝ) ≤ K := by exact_mod_cast many
  have up := upper hL b (t := (K:ℝ)/2048) (by positivity) (by linarith only [lb])
  linarith only [kb,up]

theorem dyadic_cap {q K L m : ℕ} (hL : 0 < L) (small : L ≤ 2*K)
    (top : K < 2^(m+1)) (hm : 67 ≤ m) (b : Bound q L) :
    Real.log (q:ℝ) ≤ 700*(m:ℝ) := by
  have a : L ≤ 2^(m+2) :=
    (small.trans (Nat.mul_le_mul_left 2 top.le)).trans_eq (pow_succ' 2 (m+1)).symm
  have c : 7*L ≤ 2^(m+5) := by
    calc
      _ ≤ 8*2^(m+2) := Nat.mul_le_mul (by decide) a
      _ = 2^(3+(m+2)) := by rw [pow_add (2:ℕ) 3 (m+2)]; norm_num
      _ = _ := by rw [show 3+(m+2)=m+5 by omega]
  have a' : (L:ℝ) ≤ 2^(m+2) := by exact_mod_cast a
  have c' : 7*(L:ℝ) ≤ 2^(m+5) := by exact_mod_cast c
  have e := log_cap (m+2) (show 0 < (L:ℝ) by positivity)
    (t := 0) le_rfl (by simpa using a')
  have f := log_cap (m+5) (show 0 < 7*(L:ℝ) by positivity)
    (t := 0) le_rfl (by simpa using c')
  push_cast at e f
  have h : (67:ℝ) ≤ m := by exact_mod_cast hm
  have k : max 9 (Real.log (7*(L:ℝ))) ≤ ((m:ℝ)+5)*0.694 :=
    max_le (by linarith only [h]) (by linarith only [f])
  unfold Bound at b
  linarith only [b,e,k,h]

theorem impossible {K N q a L : ℕ} (r : Row K N q a) (big : 7100 < Real.log (q:ℝ))
    (hL : 0 < L) (small : L ≤ 2*K) (b : Bound q L) : False := by
  let m := Nat.log 2 K
  have hK : 0 < K := lt_of_lt_of_le (by decide : 0 < 2000) r.many
  have dyad : 2^m ≤ K := Nat.pow_log_le_self 2 hK.ne'
  have top : K < 2^(m+1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) K
  by_cases high : 67 ≤ m
  · exact r.projected high dyad top big (dyadic_cap hL small top high b)
  · exact r.moderate (by omega) top big (linear_cap hL small r.many b)

theorem make_row {q a N K : ℕ} (good : IsNontrivial q a)
    (size : Q N q a = K) (strict : Q N 24 1 < K) (many : 2000 ≤ K) :
    Nonempty (Row K N q a) := by
  have bound : 8*N < 3*K^2 :=
    lt_of_not_ge fun h => strict.not_ge (canonical_rank N K h)
  obtain ⟨n,mono,hit⟩ := positions size
  have square (i : Fin K) : ∃ x : ℕ, q*n i+a=x^2 := IsSquare.exists_sq _ (hit i).2
  let x (i : Fin K) := Classical.choose (square i)
  exact ⟨{
    many := many
    width := by omega
    step := good.1
    start := good.2.1
    cop := good.2.2.1
    n := n
    x := x
    mono := mono
    bound := fun i => (hit i).1
    hit := fun i => Classical.choose_spec (square i)
  }⟩

theorem compare (pivot : Pivot) (small : SmallStep) {N : ℕ} (hN : 6 ≤ N)
    (q a : ℕ) (good : IsNontrivial q a) : Q N q a ≤ Q N 24 1 := by
  by_cases low : q ≤ 10 ^ 3135
  · exact small N q a hN good low
  have big : 10 ^ 3135 < q := lt_of_not_ge low
  by_contra bad
  have strict : Q N 24 1 < Q N q a := lt_of_not_ge bad
  obtain ⟨n,mono,hit,_,short⟩ := short_five (q := q) (a := a) hN rfl strict
  have hL : 0 < n 4 - n 0 := Nat.sub_pos_of_lt (mono (show (0:Fin 5) < 4 by decide))
  have p := pivot n q a good mono hit
  by_cases many : 2000 ≤ Q N q a
  · obtain ⟨r⟩ := make_row good (N := N) rfl strict many
    have length : n 4 - n 0 ≤ 2*Q N q a := by
      clear low big
      omega
    exact impossible r (by linarith only [large_step big]) hL length p
  · exact small_impossible big (lt_of_not_ge many) hL short p

end RudinShort

namespace RudinsConjecture

theorem rudins_conjecture_strong_of_pivot_small
    (P : RudinPivotTransfer.Pivot) (small : RudinPivotTransfer.SmallStep)
    (N : ℕ) (hN : 6 ≤ N) : Q N 24 1 = Qmax N :=
  (RudinPivotTransfer.score_iff N).mpr (RudinShort.compare P small hN)

end RudinsConjecture
