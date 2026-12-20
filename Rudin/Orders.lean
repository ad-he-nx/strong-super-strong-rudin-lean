/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.ArchMean

@[expose] public section


/-! Local bookkeeping with additive orders normalized to take p to
one. The order of the central square is twice the order of its root.
All distance data below are determined by the five integer indices. -/
namespace Rudin.Distances.Local
noncomputable section

def ord (p n : ℕ) : ℝ := n.factorization p
def center (s : Shape) (i : Fin 3) (q A p : ℕ) := ord p (s.value q A i)
def arm (s : Shape) (i : Fin 3) (p : ℕ) (j : Fin 4) := ord p (s.dist i j)
def gap (s : Shape) (i : Fin 3) (p : ℕ) (j k : Fin 4) := ord p (s.separation i j k)

def four (f : Fin 4 → ℝ) := f 0 + f 1 + f 2 + f 3
def six (f : Fin 4 → Fin 4 → ℝ) :=
  f 0 1 + f 0 2 + f 0 3 + f 1 2 + f 1 3 + f 2 3

theorem ord_nonneg (p n : ℕ) : 0 ≤ ord p n := Nat.cast_nonneg _
theorem ord_gap (p n : ℕ) : ord p n = 0 ∨ 1 ≤ ord p n := by
  rcases Nat.eq_zero_or_pos (n.factorization p) with he|he
  · left; simp [ord,he]
  · right; unfold ord; exact_mod_cast he

theorem ord_mul (p : ℕ) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    ord p (m*n) = ord p m + ord p n := by
  simp [ord,Nat.factorization_mul hm.ne' hn.ne']

variable (s : Shape) (i : Fin 3) (p : ℕ)

theorem arms : four (arm s i p) = ord p (s.U i) := by
  have := s.dist_pos i 0
  have := s.dist_pos i 1
  have := s.dist_pos i 2
  have := s.dist_pos i 3
  rw [←s.dist_product i]
  repeat rw [ord_mul p (by positivity) (by positivity)]
  rfl

theorem gaps : six (gap s i p) = ord p (s.V i) := by
  have := Arch.sep_pos s i (by decide : (0:Fin 4) < 1)
  have := Arch.sep_pos s i (by decide : (0:Fin 4) < 2)
  have := Arch.sep_pos s i (by decide : (0:Fin 4) < 3)
  have := Arch.sep_pos s i (by decide : (1:Fin 4) < 2)
  have := Arch.sep_pos s i (by decide : (1:Fin 4) < 3)
  have := Arch.sep_pos s i (by decide : (2:Fin 4) < 3)
  rw [←s.sep_product i]
  repeat rw [ord_mul p (by positivity) (by positivity)]
  rfl

theorem arm_le (j : Fin 4) : arm s i p j ≤ ord p (s.U i) := by
  have hp (k : Fin 4) : 0 ≤ arm s i p k := ord_nonneg _ _
  rw [←arms,four]
  fin_cases j <;> simp only [Fin.reduceFinMk] <;> linarith [hp 0,hp 1,hp 2,hp 3]

theorem center_gap {q A : ℕ} (h : Valid s q A) :
    center s i q A p = 0 ∨ 2 ≤ center s i q A p := by
  obtain ⟨x,hx⟩ := h.interior i
  have hp := s.val_pos q h.positive i
  have hx' : 0 < x := by by_contra! hle; simp [hx,show x = 0 by omega] at hp
  rw [center,hx,ord_mul p hx' hx']
  rcases ord_gap p x with hh|hh
  · left; linarith
  · right; linarith

end
end Rudin.Distances.Local
