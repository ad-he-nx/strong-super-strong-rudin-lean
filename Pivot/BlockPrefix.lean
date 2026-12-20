module

public import Pivot.WindowHypotheses

@[expose] public section

/-!
Kravatskiy's prefix selection as in Pivot.WindowPrefix, but with two
lengths, slope 160, and an extra span test for the shorter length.
-/
set_option autoImplicit false
noncomputable section
namespace RudinWindow
open RudinsConjecture

def Extended : Prop :=
  ∀ q a : ℕ, 4*10^23 ≤ q → q ≤ 2^7500 → 0 < a → q.Coprime a → 8 ∣ q →
    ∀ d : ℕ, d=20 ∨ d=25 → ∀ s : Fin (d+1) → ℕ, StrictMono s →
      s 0 = 0 → (∀ i, s i ≤ 160*i.val) → (d=20 → ∀ i, s i ≤ 246) →
      (∀ i, IsSquare (q*s i+a)) → False

theorem slope {K : ℕ} (lo : 27 ≤ K) (hi : K ≤ 401) : t K ≤ 160*(K-25) := by
  by_cases edge : K=401
  · subst K
    decide
  have up : 8*t K + 2*K ≤ 3*K^2 := by
    rcases scaled (show 0 < K by omega) with h|h <;> omega
  have poly : 3*K^2 + 32000 ≤ 1282*K := by
    have left : (27:ℤ) ≤ K := by exact_mod_cast lo
    have right : (K:ℤ) ≤ 400 := by exact_mod_cast (show K ≤ 400 by omega)
    have bound : 3*(K:ℤ)^2 + 32000 ≤ 1282*K := by
      nlinarith only [right,mul_nonneg (sub_nonneg.mpr left) (sub_nonneg.mpr right)]
    exact_mod_cast bound
  omega

theorem choice {K : ℕ} (lo : 22 ≤ K) (hi : K ≤ 401) :
    ∃ d : ℕ, (d=20 ∨ d=25) ∧ t K ≤ 160*(K-d) ∧ (d=20 → t K ≤ 247) := by
  by_cases small : K ≤ 26
  · have h : t K ≤ 247 := (ordered.monotone (Nat.sub_le_sub_right small 1)).trans (by decide)
    exact ⟨20,Or.inl rfl,by omega,fun _ => h⟩
  exact ⟨25,Or.inr rfl,slope (by omega) hi,by omega⟩

theorem Extended.exclude {K N q a : ℕ} (profile : Extended)
    (big : 4*10^23 ≤ q) (bits : q ≤ 2^7500) (eight : 8 ∣ q)
    (n : Fin K → ℕ) (lo : 22 ≤ K) (hi : K ≤ 401)
    (len : N ≤ t K) (mono : StrictMono n) (bound : ∀ i, n i < N)
    (hit : ∀ i, IsSquare (q*n i+a)) (good : IsNontrivial q a) : False := by
  obtain ⟨d,dim,stride160,short⟩ := choice lo hi
  let zero : Fin K := ⟨0,by omega⟩
  let weight (i : Fin K) := (n i : ℤ) - 160*i.val
  obtain ⟨j,_,mx⟩ := Finset.exists_max_image Finset.univ weight ⟨zero,Finset.mem_univ _⟩
  have small : j.val + d < K := by
    have w := mx zero (Finset.mem_univ _)
    have z : zero.val = 0 := rfl
    unfold weight at w
    have cap := (bound j).trans_le (len.trans stride160)
    omega
  let ix (i : Fin (d+1)) : Fin K := ⟨j.val+i.val,by omega⟩
  let s (i : Fin (d+1)) := n (ix i)-n j
  have index (i : Fin (d+1)) : (ix i).val = j.val+i.val := rfl
  have ge (i : Fin (d+1)) : n j ≤ n (ix i) :=
    mono.monotone (show j.val ≤ (ix i).val by rw [index]; omega)
  have start : ix 0 = j := Fin.ext (by rw [index]; rfl)
  refine profile q (q*n j+a) big bits (good.2.1.trans (Nat.le_add_left _ _))
    ((Nat.coprime_mul_left_add_right q a _).mpr good.2.2.1) eight d dim s ?_ ?_ ?_ ?_ ?_
  · intro i k lt
    have pair : ix i < ix k := show (ix i).val < (ix k).val by
      rw [index,index]
      exact Nat.add_lt_add_left (show i.val < k.val from lt) _
    have inc := mono pair
    have base := ge i
    unfold s
    omega
  · unfold s
    rw [start,Nat.sub_self]
  · intro i
    have w := mx (ix i) (Finset.mem_univ _)
    unfold weight at w
    rw [index] at w
    unfold s
    omega
  · intro h i
    have v := (bound (ix i)).trans_le (len.trans (short h))
    unfold s
    omega
  · intro i
    unfold s
    rw [←add_assoc,←mul_add,Nat.sub_add_cancel (ge i)]
    exact hit (ix i)

end RudinWindow
