/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.Data.Fintype.Card

@[expose] public section


/-! Moment inequalities for a finite collection of weighted signs.
The proof exchanges sums and keeps the diagonal, avoiding any appeal to
matrix rank or an eigenvalue calculation. -/
namespace Rudin.Signs
open Finset
noncomputable section

abbrev Bits := ℕ → ℕ → Bool
def sgn (u : Bits) (i p : ℕ) : ℝ := if u i p then 1 else -1

def gram (P : Finset ℕ) (w : ℕ → ℝ) (u : Bits) (i j : ℕ) : ℝ :=
  ∑ p ∈ P, w p * (sgn u i p * sgn u j p)

variable {I P T : Finset ℕ} {w : ℕ → ℝ} {u : Bits} {L c U : ℝ}

@[simp] theorem self (u : Bits) (i p : ℕ) : sgn u i p * sgn u i p = 1 := by
  unfold sgn; split <;> norm_num

theorem diag (P : Finset ℕ) (w : ℕ → ℝ) (u : Bits) (i : ℕ) :
    gram P w u i i = ∑ p ∈ P, w p := by simp [gram]

private theorem exchange {α : Type*} (I : Finset ℕ) (P : Finset α)
    (f : α → ℝ) (g : ℕ → α → ℝ) :
    (∑ i ∈ I, ∑ j ∈ I, ∑ p ∈ P, f p * (g i p * g j p)) =
    ∑ p ∈ P, f p * (∑ i ∈ I, g i p)^2 := by
  rw [← sum_product']
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  rw [sum_product, sq, sum_mul_sum]
  simp_rw [mul_sum]

theorem totals (I P : Finset ℕ) (w : ℕ → ℝ) (u : Bits) :
    (∑ i ∈ I, ∑ j ∈ I, gram P w u i j) =
    ∑ p ∈ P, w p * (∑ i ∈ I, sgn u i p)^2 :=
  exchange _ _ _ _

theorem nonneg (I : Finset ℕ) (hw : ∀ p ∈ P, 0 ≤ w p) (u : Bits) :
    0 ≤ ∑ i ∈ I, ∑ j ∈ I, gram P w u i j := by
  rw [totals]
  exact sum_nonneg fun p hp => mul_nonneg (hw p hp) (sq_nonneg _)

theorem second (I : Finset ℕ) (hw : ∀ p ∈ P, 0 ≤ w p) (u : Bits) :
    (I.card:ℝ)^2 * (∑ p ∈ P, w p^2) ≤ ∑ i ∈ I, ∑ j ∈ I, gram P w u i j ^ 2 := by
  let f (z : ℕ × ℕ) := w z.1 * w z.2
  let g (i : ℕ) (z : ℕ × ℕ) := sgn u i z.1 * sgn u i z.2
  have he (i j : ℕ) : gram P w u i j ^ 2 =
      ∑ z ∈ P ×ˢ P, f z * (g i z * g j z) := by
    unfold gram
    rw [sq,sum_mul_sum,sum_product]
    refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
    dsimp [f,g]
    ring
  simp_rw [he]
  rw [exchange,sum_product,mul_sum]
  apply sum_le_sum
  intro p hp
  apply le_trans _ (single_le_sum (f:=fun q => f (p,q) * (∑ i ∈ I, g i (p,q))^2)
      (fun q hq => mul_nonneg (mul_nonneg (hw p hp) (hw q hq)) (sq_nonneg _)) hp)
  simp [f,g,sq,mul_comm]

/-- Summation with an exceptional diagonal. -/
theorem sum_pairs {F : ℕ → ℕ → ℝ} {A B : ℝ}
    (hd : ∀ i ∈ I, F i i = A) (ho : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → F i j ≤ B) :
    (∑ i ∈ I, ∑ j ∈ I, F i j) ≤ (I.card:ℝ)*(A+((I.card:ℝ)-1)*B) := by
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun i hi => ?_
  rw [← sum_erase_add _ _ hi,hd i hi,add_comm]
  apply add_le_add_right
  calc
    _ ≤ ∑ _j ∈ I.erase i, B := sum_le_sum fun j hj =>
      ho i hi j (mem_erase.mp hj).2 (mem_erase.mp hj).1.symm
    _ = _ := by
      rw [sum_const,nsmul_eq_mul,card_erase_of_mem hi,Nat.cast_sub (card_pos.mpr ⟨i,hi⟩),
        Nat.cast_one]

structure Bounds (I P : Finset ℕ) (w : ℕ → ℝ) (u : Bits) (L c U : ℝ) : Prop where
  wt : ∀ p ∈ P, 0 ≤ w p
  sum : ∑ p ∈ P, w p = L
  wide : U ≤ c
  lower : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → -c ≤ gram P w u i j
  upper : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → gram P w u i j ≤ 2*U-c

theorem Bounds.square (h : Bounds I P w u L c U) :
    (I.card:ℝ) * (∑ p ∈ P, w p^2) ≤
      L^2 + 2*(c-U)*L + ((I.card:ℝ)-1)*(U^2-(c-U)^2) ∨ I.card = 0 := by
  by_cases hI : I.card = 0
  · exact Or.inr hI
  left
  let F (i j : ℕ) := gram P w u i j ^ 2 + 2*(c-U)*gram P w u i j
  have hd (i : ℕ) (_ : i ∈ I) : F i i = L^2 + 2*(c-U)*L := by
    unfold F; rw [diag,h.sum]
  have ho (i : ℕ) (hi : i ∈ I) (j : ℕ) (hj : j ∈ I) (hne : i ≠ j) :
      F i j ≤ U^2-(c-U)^2 := by
    unfold F
    nlinarith only [mul_nonneg (sub_nonneg.mpr (h.lower i hi j hj hne))
      (sub_nonneg.mpr (h.upper i hi j hj hne))]
  have hh := sum_pairs hd ho
  unfold F at hh
  simp_rw [sum_add_distrib,← mul_sum] at hh
  have hp : (0:ℝ) < I.card := by exact_mod_cast Nat.pos_of_ne_zero hI
  apply le_of_mul_le_mul_left _ hp
  rw [← mul_assoc,← sq]
  exact (second I h.wt u).trans ((le_add_of_nonneg_right
    (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr h.wide)) (nonneg I h.wt u))).trans hh)

/-- A convenient relaxation of the trace inequality. -/
theorem Bounds.rank (h : Bounds I P w u L c U) (hi : 1 < (I.card:ℝ)) :
    ((I.card:ℝ)-1-P.card)*L^2 ≤ (P.card:ℝ)*(I.card-1:ℝ)*U^2 := by
  have hf := h.square.resolve_right (by intro he; norm_num [he] at hi)
  have hc : L^2 ≤ (P.card:ℝ)*(∑ p ∈ P, w p^2) := by
    rw [← h.sum]
    simpa using sum_sq_le_sum_mul_sum_of_sq_le_mul P (r:=w) (f:=fun _ => (1:ℝ))
      (g:=fun p => w p^2) (fun _ _ => le_rfl.trans zero_le_one)
      (fun _ _ => sq_nonneg _) (fun _ _ => by simp)
  have hh : ((I.card:ℝ)-1)*(∑ p ∈ P, w p^2) ≤ L^2+((I.card:ℝ)-1)*U^2 := by
    apply le_of_mul_le_mul_left _ (by linarith : 0 < (I.card:ℝ))
    linarith only [mul_le_mul_of_nonneg_left hf (sub_nonneg.mpr hi.le),
      sq_nonneg (((I.card:ℝ)-1)*(c-U)-L),mul_nonneg (sub_nonneg.mpr hi.le) (sq_nonneg U)]
  linarith only [mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr hi.le),
    mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) P.card)]

theorem same_bits (I T : Finset ℕ) (u : Bits) (hi : 0 < I.card) :
    ∃ J ⊆ I, I.card ≤ 2^T.card*J.card ∧
      ∀ p ∈ T, ∀ i ∈ J, ∀ j ∈ J, u i p = u j p := by
  classical
  let f (i : ℕ) : ↥T → Bool := fun p => u i p
  let n := (I.card-1)/2^T.card
  have hp : 0 < 2^T.card := by positivity
  have hn : (univ : Finset (↥T → Bool)).card * n < I.card := by
    have := Nat.mul_div_le (I.card-1) (2^T.card)
    simp only [card_univ,Fintype.card_fun,Fintype.card_bool,Fintype.card_coe]
    unfold n
    omega
  obtain ⟨y,_,hy⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (f:=f) (fun i _ => mem_univ (f i)) hn
  refine ⟨_,filter_subset (fun i => f i = y) I,?_,?_⟩
  · have := (Nat.div_lt_iff_lt_mul hp).mp hy
    rw [mul_comm] at this
    omega
  · intro p hp i hi j hj
    exact congrFun ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm) ⟨p,hp⟩

theorem compression {B : ℝ} (hi : 0 < I.card) (ht : T ⊆ P)
    (hw : ∀ p ∈ P, 0 ≤ w p) (hL : ∑ p ∈ P, w p = L) (hb : B ≤ L)
    (ho : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → gram P w u i j ≤ B) :
    (I.card:ℝ)*((∑ p ∈ T, w p)-B) ≤ 2^T.card*(L-B) := by
  obtain ⟨J,hj,hcard,hconst⟩ := same_bits I T u hi
  have hpos : 0 < J.card := Nat.pos_of_ne_zero fun he => by rw [he,mul_zero] at hcard; omega
  obtain ⟨a,ha⟩ := card_pos.mp hpos
  have hlow : (J.card:ℝ)^2 * (∑ p ∈ T, w p) ≤ ∑ i ∈ J, ∑ j ∈ J, gram P w u i j := by
    rw [totals,mul_sum]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg ht
      (fun p hp _ => mul_nonneg (hw p hp) (sq_nonneg _)))
    apply sum_le_sum
    intro p hp
    have he : ∑ i ∈ J, sgn u i p = (J.card:ℝ) * sgn u a p := by
      rw [← nsmul_eq_mul,← sum_const]
      exact sum_congr rfl fun i h => by unfold sgn; rw [hconst p hp i h a ha]
    rw [he,mul_pow,show sgn u a p ^ 2 = 1 by rw [sq,self],mul_one,mul_comm]
  have hhigh := sum_pairs (I:=J) (A:=L) (F:=gram P w u)
    (fun i _ => (diag _ _ _ _).trans hL) (fun i hi j hj' => ho i (hj hi) j (hj hj'))
  have hcmp : (J.card:ℝ)*((∑ p ∈ T, w p)-B) ≤ L-B := by
    apply le_of_mul_le_mul_left _ (by exact_mod_cast hpos : (0:ℝ) < J.card)
    linarith only [hlow,hhigh]
  rcases le_total (∑ p ∈ T, w p) B with h|h
  · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr h))
      (mul_nonneg (by positivity) (sub_nonneg.mpr hb))
  · have hc : (I.card:ℝ) ≤ 2^T.card * (J.card:ℝ) := by exact_mod_cast hcard
    exact le_trans (mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr h))
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hcmp (by positivity))

end
end Rudin.Signs
