module

public import Pivot.PrimeRows

@[expose] public section

/-! Root sizes supply the common shift of the sign matrix. -/

set_option autoImplicit false
noncomputable section
namespace RudinShort

theorem same_mass (x : ℝ) (u v : Bool) :
    x + x * val u * val v = if u=v then 2*x else 0 := by
  cases u <;> cases v <;> norm_num [val] <;> ring

theorem diff_mass (x : ℝ) (u v : Bool) :
    x - x * val u * val v = if u≠v then 2*x else 0 := by
  cases u <;> cases v <;> norm_num [val] <;> ring

namespace Chart
variable {K : ℕ} (d : Chart K)

theorem equal_signs (i j : Fin K) :
    d.total + d.gram i j =
    2*(∑ p ∈ d.S.filter (fun p => d.bit p i = d.bit p j), d.w p) := by
  unfold total gram sign
  rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_filter]
  exact Finset.sum_congr rfl fun _ _ => same_mass _ _ _

theorem unequal_signs (i j : Fin K) :
    d.total - d.gram i j =
    2*(∑ p ∈ d.S.filter (fun p => d.bit p i ≠ d.bit p j), d.w p) := by
  unfold total gram sign
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_filter]
  exact Finset.sum_congr rfl fun _ _ => diff_mass _ _ _

end Chart

def shift (q N a : ℕ) : ℝ :=
  Real.log ((q*N+a : ℕ) : ℝ) - (Real.log (q:ℝ) + Real.log (N:ℝ))

def budget (m : ℕ) : ℝ := 1.388*((m:ℝ)+3)

theorem budget_nonneg (m : ℕ) : 0 ≤ budget m := by unfold budget; positivity

theorem shift_nonneg {q N a : ℕ} (hq : 0 < q) (hn : 0 < N) : 0 ≤ shift q N a := by
  unfold shift
  apply sub_nonneg.mpr
  rw [← Real.log_mul (by positivity : (q:ℝ) ≠ 0) (by positivity : (N:ℝ) ≠ 0)]
  exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_add_right (q*N) a)

/-- The dyadic budget is a rational upper bound on log(16 N). -/
theorem fits {N K m : ℕ} (hn : 0 < N) (width : N ≤ K^2) (dyad : K < 2^(m+1)) :
    4*Real.log 2 + Real.log (N:ℝ) ≤ budget m := by
  have size : (N:ℝ) ≤ ((2:ℝ)^(m+1))^2 := by
    exact_mod_cast width.trans (Nat.pow_le_pow_left dyad.le 2)
  have e := Real.log_le_log (by positivity : 0 < (N:ℝ)) size
  rw [Real.log_pow,Real.log_pow] at e
  have f := mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le
    (Nat.cast_nonneg (α := ℝ) (m+1))
  push_cast at e f
  unfold budget
  linarith only [Real.log_two_lt_d9,e,f]

/-- Pass directly from integer polynomial bounds to the centered inequalities. -/
theorem sandwich {q N a x y : ℕ} (hq : 0 < q) (hn : 0 < N) (hx : 0 < x) (hy : 0 < y)
    (left : x^2*(q*N+a) ≤ 8*(q*N)^2) (right : y^2 ≤ 16*(q*N+a))
    {G B : ℝ} (plus : Real.log (q:ℝ) + G ≤ 2*Real.log (x:ℝ))
    (minus : Real.log (q:ℝ) - G ≤ 2*Real.log (y:ℝ))
    (cap : 4*Real.log 2 + Real.log (N:ℝ) ≤ B) :
    -B ≤ G + shift q N a ∧ G + shift q N a ≤ B := by
  let D := q*N+a
  have pos : 0 < D := by unfold D; positivity
  have l : Real.log ((x:ℝ)^2*(D:ℝ)) ≤ Real.log (8*((q:ℝ)*(N:ℝ))^2) := by
    apply Real.log_le_log (by positivity)
    unfold D
    exact_mod_cast left
  have r : Real.log ((y:ℝ)^2) ≤ Real.log (16*(D:ℝ)) := by
    apply Real.log_le_log (by positivity)
    unfold D
    exact_mod_cast right
  have log8 : Real.log 8 = 3*Real.log 2 := by
    rw [show (8:ℝ)=2^3 by norm_num,Real.log_pow]
    norm_num
  have log16 : Real.log 16 = 4*Real.log 2 := by
    rw [show (16:ℝ)=2^4 by norm_num,Real.log_pow]
    norm_num
  rw [Real.log_mul (by positivity : (x:ℝ)^2 ≠ 0) (by positivity),
      Real.log_pow, Real.log_mul (by norm_num : (8:ℝ) ≠ 0) (by positivity),
      log8, Real.log_pow, Real.log_mul (by positivity : (q:ℝ) ≠ 0) (by positivity)] at l
  rw [Real.log_pow,Real.log_mul (by norm_num : (16:ℝ) ≠ 0) (by positivity), log16] at r
  norm_num only [Nat.cast_ofNat] at l r
  change -B ≤ G + (Real.log (D:ℝ) - (Real.log (q:ℝ) + Real.log (N:ℝ))) ∧
    G + (Real.log (D:ℝ) - (Real.log (q:ℝ) + Real.log (N:ℝ))) ≤ B
  constructor
  · linarith only [r,minus,cap]
  · linarith only [l,plus,cap,Real.log_two_gt_d9]

namespace Row
variable {K N q a : ℕ} (r : Row K N q a)

include r in
theorem length_pos : 0 < N := lt_of_le_of_lt (Nat.zero_le _) (r.bound r.lo)

theorem log_plus {i j : Fin K} (lt : i < j) :
    Real.log (q:ℝ) + r.chart.gram i j ≤ 2*Real.log ((2*(r.x j-r.x i) : ℕ) : ℝ) := by
  rw [← r.total, Chart.equal_signs]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have pos := Nat.sub_pos_of_lt (r.sorted lt)
  refine weight_sum_le (q := q) (by positivity) _ (Finset.filter_subset _ _) ?_
  intro p hp
  exact r.agree (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2

theorem log_minus (i j : Fin K) :
    Real.log (q:ℝ) - r.chart.gram i j ≤ 2*Real.log ((2*(r.x j+r.x i) : ℕ) : ℝ) := by
  rw [← r.total, Chart.unequal_signs]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have pos := r.positive j
  refine weight_sum_le (q := q) (by positivity) _ (Finset.filter_subset _ _) ?_
  intro p hp
  exact r.differ (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2

theorem delta {i j : Fin K} (le : i ≤ j) :
    (2*(r.x j-r.x i))^2*(q*N+a) ≤ 8*(q*N)^2 := by
  let x := r.x j-r.x i
  let y := r.x j+r.x i
  have xy : x*y ≤ q*N := (r.pair le).trans_le
    (Nat.mul_le_mul_left _ ((Nat.sub_le _ _).trans (r.bound j).le))
  have yy : a ≤ y^2 := calc
    _ ≤ q*r.n i+a := Nat.le_add_left _ _
    _ = _ := r.hit i
    _ ≤ _ := Nat.pow_le_pow_left (Nat.le_add_left _ _) 2
  have p : x^2*a ≤ (q*N)^2 := calc
    _ ≤ x^2*y^2 := Nat.mul_le_mul_left _ yy
    _ = (x*y)^2 := (mul_pow x y 2).symm
    _ ≤ _ := Nat.pow_le_pow_left xy 2
  have u : x^2*(q*N) ≤ (q*N)^2 := by
    rw [sq (q*N)]
    exact Nat.mul_le_mul_right _ (r.range_sq le)
  change (2*x)^2*(q*N+a) ≤ 8*(q*N)^2
  nlinarith only [p,u]

theorem sigma {i j : Fin K} (le : i ≤ j) :
    (2*(r.x j+r.x i))^2 ≤ 16*(q*N+a) := by
  have t := r.sorted.monotone le
  have size : r.x j^2 ≤ q*N+a := by
    rw [← r.hit j]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (r.bound j).le) _
  calc
    _ ≤ (4*r.x j)^2 := Nat.pow_le_pow_left (by omega) 2
    _ = 16*r.x j^2 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ size

theorem off_increasing {m : ℕ} (dyad : K < 2^(m+1)) {i j : Fin K} (lt : i < j) :
    -budget m ≤ r.chart.gram i j + shift q N a ∧
    r.chart.gram i j + shift q N a ≤ budget m := by
  have pos := r.positive j
  have gap := Nat.sub_pos_of_lt (r.sorted lt)
  exact sandwich r.step r.length_pos (by positivity) (by positivity)
    (r.delta lt.le) (r.sigma lt.le) (r.log_plus lt) (r.log_minus i j)
    (fits r.length_pos r.width dyad)

theorem off {m : ℕ} (dyad : K < 2^(m+1)) (i j : Fin K) (ne : i ≠ j) :
    -budget m ≤ r.chart.gram i j + shift q N a ∧
    r.chart.gram i j + shift q N a ≤ budget m := by
  rcases lt_or_gt_of_ne ne with h|h
  · exact r.off_increasing dyad h
  · rw [r.chart.symmetric]
    exact r.off_increasing dyad h

end Row
end RudinShort
