/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Refined

@[expose] public section


/-! Label the four remaining hits in increasing order for any choice
of interior center. Indices before the center give imaginary slopes. -/
namespace Rudin.Distances.Shape
variable (s : Shape) (i : Fin 3)

def point : Fin 3 → Fin 4 → ℕ :=
  ![![0,s.a+s.b,s.a+s.b+s.c,s.span],
    ![0,s.a,s.a+s.b+s.c,s.span],
    ![0,s.a,s.a+s.b,s.span]]

def delta (j : Fin 4) : ℤ := (s.point i j:ℤ)-s.location i
def dist (j : Fin 4) := (s.delta i j).natAbs
def sample (q A : ℕ) (j : Fin 4) := A+q*s.point i j
def separation (j k : Fin 4) := s.point i k - s.point i j

theorem ordered : StrictMono (s.point i) := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro j
  have := s.ha
  have := s.hb
  have := s.hc
  have := s.hd
  fin_cases i <;> fin_cases j <;> simp [point,span] <;> omega

theorem point_le (j : Fin 4) : s.point i j ≤ s.span :=
  ((s.ordered i).monotone (show j ≤ 3 by omega)).trans_eq (by fin_cases i <;> rfl)

theorem side (j : Fin 4) :
    (j.val ≤ i.val → s.point i j < s.location i) ∧
    (i.val < j.val → s.location i < s.point i j) := by
  have := s.ha
  have := s.hb
  have := s.hc
  have := s.hd
  fin_cases i <;> fin_cases j <;> simp [point,location,span] <;> omega

theorem dist_pos (j : Fin 4) : 0 < s.dist i j := by
  have := s.side i j
  unfold dist delta
  omega

theorem dist_le (j : Fin 4) : s.dist i j ≤ s.span := by
  have := s.point_le i j
  have := s.interior i
  unfold dist delta
  omega

theorem left (j : Fin 4) (h : j.val ≤ i.val) :
    s.point i j+s.dist i j = s.location i := by
  have := (s.side i j).1 h
  unfold dist delta
  omega

theorem right (j : Fin 4) (h : i.val < j.val) :
    s.location i+s.dist i j = s.point i j := by
  have := (s.side i j).2 h
  unfold dist delta
  omega

theorem all_hits {q A : ℕ} (h : Valid s q A) (j : Fin 4) : IsSquare (s.sample i q A j) := by
  have h₀ := h.interior 0
  have h₁ := h.interior 1
  have h₂ := h.interior 2
  fin_cases i <;> fin_cases j <;> first | exact h₀ | exact h₁ | exact h₂ | exact h.last |
    simpa [sample,point] using h.first

theorem dist_product :
    s.dist i 0 * s.dist i 1 * s.dist i 2 * s.dist i 3 = s.U i := by
  fin_cases i <;> simp only [U,Fin.reduceFinMk,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two] <;> congr 3 <;> simp [dist,delta,point,location,span] <;> omega

theorem sep_product :
    s.separation i 0 1 * s.separation i 0 2 * s.separation i 0 3 *
    s.separation i 1 2 * s.separation i 1 3 * s.separation i 2 3 = s.V i := by
  fin_cases i <;> simp only [V,Fin.reduceFinMk,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two] <;> congr 5 <;> simp [separation,point,span] <;> omega

end Rudin.Distances.Shape
