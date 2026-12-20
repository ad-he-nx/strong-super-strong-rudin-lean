module

public import Pivot.WindowHypotheses

@[expose] public section

/-!
The 21-hit profile in the default rank window is forced by a maximum of
the excess over the line of slope 90. This is the sign-reversed version
of the standard minimum argument. It does not assume a canonical step.
-/
set_option autoImplicit false
noncomputable section
namespace RudinWindow
open RudinsConjecture

theorem rank_prefix {K N q a : ℕ} (n : Fin K → ℕ) (lo : 22 ≤ K) (hi : K ≤ 219)
    (len : N ≤ t K) (mono : StrictMono n) (bound : ∀ i, n i < N)
    (hit : ∀ i, IsSquare (q*n i+a)) (good : IsNontrivial q a) :
    ∃ b : ℕ, 0 < b ∧ q.Coprime b ∧ ∃ s : Fin 21 → ℕ, StrictMono s ∧
      s 0 = 0 ∧ (∀ i, s i ≤ 90*i.val) ∧ (∀ i, IsSquare (q*s i+b)) := by
  let zero : Fin K := ⟨0,by omega⟩
  let weight (i : Fin K) := (n i : ℤ) - 90*i.val
  obtain ⟨j,_,mx⟩ := Finset.exists_max_image Finset.univ weight ⟨zero,Finset.mem_univ _⟩
  have small : j.val + 20 < K := by
    have w := mx zero (Finset.mem_univ _)
    have z : zero.val = 0 := rfl
    unfold weight at w
    have cap := (bound j).trans_le (len.trans (stride lo hi))
    omega
  let ix (i : Fin 21) : Fin K := ⟨j.val+i.val,by omega⟩
  let s (i : Fin 21) := n (ix i)-n j
  have index (i : Fin 21) : (ix i).val = j.val+i.val := rfl
  have ge (i : Fin 21) : n j ≤ n (ix i) :=
    mono.monotone (show j.val ≤ (ix i).val by rw [index]; omega)
  have start : ix 0 = j := Fin.ext (by rw [index]; rfl)
  refine ⟨q*n j+a,good.2.1.trans (Nat.le_add_left _ _),
    (Nat.coprime_mul_left_add_right q a _).mpr good.2.2.1,s,?_,?_,?_,?_⟩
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
  · intro i
    unfold s
    rw [←add_assoc,←mul_add,Nat.sub_add_cancel (ge i)]
    exact hit (ix i)

end RudinWindow
