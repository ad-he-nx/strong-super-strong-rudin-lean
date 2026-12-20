/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.CrossRatio

@[expose] public section


/-! Squared absolute values after clearing the distance factors. -/
namespace Rudin.Distances.Arch
open Complex
noncomputable section

def D (s : Shape) : ℝ := s.span
def L (s : Shape) (i : Fin 3) : ℝ := s.location i
def R (s : Shape) (i : Fin 3) : ℝ := D s - L s i
def C (s : Shape) (i : Fin 3) (q A : ℕ) : ℝ := s.value q A i
def wide (s : Shape) (i : Fin 3) (q A : ℕ) : ℝ := C s i q A + q*D s
def d (s : Shape) (i : Fin 3) (j : Fin 4) : ℝ := s.dist i j
def pair (s : Shape) (i : Fin 3) (z : Fin 4 → ℂ) (j k : Fin 4) :=
  normSq (z j-z k) * (d s i j*d s i k)
def cost (s : Shape) (i : Fin 3) (z : Fin 4 → ℂ) (t : Fin 3) :=
  normSq (term z t)*(s.U i:ℝ)

variable {s : Shape} {q A : ℕ} {z : Fin 4 → ℂ} {i : Fin 3}

theorem left_pos (s : Shape) (i : Fin 3) : 0 < L s i := by
  unfold L
  exact_mod_cast (s.interior i).1

theorem right_pos (s : Shape) (i : Fin 3) : 0 < R s i := by
  unfold R D L
  exact sub_pos.mpr (by exact_mod_cast (s.interior i).2)

theorem cpos (hv : Valid s q A) (i : Fin 3) : 0 < C s i q A := by
  unfold C
  exact_mod_cast s.val_pos q hv.positive i

theorem dpos (s : Shape) (i : Fin 3) (j : Fin 4) : 0 < d s i j := by
  unfold d
  exact_mod_cast s.dist_pos i j

theorem decomp (s : Shape) (i : Fin 3) : L s i + R s i = D s := by unfold R; ring

theorem dleft {j : Fin 4} (h : j.val ≤ i.val) : d s i j ≤ L s i := by
  unfold d L
  have hh : s.dist i j ≤ s.location i := by have := s.left i j h; omega
  exact_mod_cast hh

theorem dright {j : Fin 4} (h : i.val < j.val) : d s i j ≤ R s i := by
  unfold d R D L
  rw [le_sub_iff_add_le]
  exact_mod_cast (show s.dist i j+s.location i ≤ s.span by
    have := s.right i j h; have := s.point_le i j; omega)

theorem first_size (h : Slopes s i q A z) {j : Fin 4} (hj : j.val ≤ i.val) :
    normSq (z j)*d s i j + q*d s i j = C s i q A := by
  unfold d C
  rw [h.size j,Shape.value,Shape.sample,←s.left i j hj]
  push_cast
  ring

theorem last_size (h : Slopes s i q A z) {j : Fin 4} (hj : i.val < j.val) :
    normSq (z j)*d s i j = C s i q A + q*d s i j := by
  unfold d C
  rw [h.size j,Shape.sample,←s.right i j hj,Shape.value]
  push_cast
  ring

theorem pair_pos {j k : Fin 4} (h : Slopes s i q A z) (ha : 0 < A) (hk : j ≠ k) :
    0 < pair s i z j k :=
  mul_pos (normSq_pos.mpr (sub_ne_zero.mpr ((h.injective ha).ne hk)))
    (mul_pos (dpos s i j) (dpos s i k))

theorem pair_bound {j k : Fin 4} {B M : ℝ} (hm : 0 ≤ M)
    (hj : d s i j ≤ B) (hk : d s i k ≤ B)
    (hx : normSq (z j)*d s i j ≤ M) (hy : normSq (z k)*d s i k ≤ M) :
    pair s i z j k ≤ 4*M*B := by
  have h₁ : normSq (z j-z k) ≤ 2*(normSq (z j)+normSq (z k)) := by
    simp only [normSq_apply,sub_re,sub_im]
    nlinarith only [sq_nonneg ((z j).re+(z k).re),sq_nonneg ((z j).im+(z k).im)]
  unfold pair
  linarith only [mul_le_mul_of_nonneg_right h₁ (mul_pos (dpos s i j) (dpos s i k)).le,
    mul_le_mul hx hk (dpos s i k).le hm,mul_le_mul hy hj (dpos s i j).le hm]

theorem opposite (hv : Valid s q A) (h : Slopes s i q A z) {j k : Fin 4}
    (hj : j.val ≤ i.val) (hk : i.val < k.val) : pair s i z j k ≤ C s i q A * D s := by
  have he : normSq (z j-z k) = normSq (z j)+normSq (z k) := by
    rw [normSq_sub]
    simp [h.imag j hj,h.real k hk]
  have hw : d s i j + d s i k ≤ D s := (add_le_add (dleft hj) (dright hk)).trans_eq (decomp _ _)
  unfold pair
  rw [he]
  linarith only [mul_le_mul_of_nonneg_left hw (cpos hv i).le,
    congrArg (fun x => x*d s i k) (first_size h hj),
    congrArg (fun x => x*d s i j) (last_size h hk)]

theorem imag_pair (hv : Valid s q A) (h : Slopes s i q A z) {j k : Fin 4}
    (hj : j.val ≤ i.val) (hk : k.val ≤ i.val) :
    pair s i z j k ≤ 4*C s i q A * L s i := by
  apply pair_bound (cpos hv i).le (dleft hj) (dleft hk)
  · exact (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg q) (dpos s i j).le)).trans_eq
      (first_size h hj)
  · exact (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg q) (dpos s i k).le)).trans_eq
      (first_size h hk)

theorem widen (s : Shape) (i : Fin 3) (q A : ℕ) : C s i q A ≤ wide s i q A :=
  le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg q) (Nat.cast_nonneg _))

theorem real_pair (hv : Valid s q A) (h : Slopes s i q A z) {j k : Fin 4}
    (hj : i.val < j.val) (hk : i.val < k.val) :
    pair s i z j k ≤ 4*wide s i q A * R s i := by
  apply pair_bound ((cpos hv i).le.trans (widen _ _ _ _)) (dright hj) (dright hk)
  · rw [last_size h hj,wide]
    exact add_le_add_right (mul_le_mul_of_nonneg_left (by unfold d D; exact_mod_cast s.dist_le i j)
      (Nat.cast_nonneg q)) _
  · rw [last_size h hk,wide]
    exact add_le_add_right (mul_le_mul_of_nonneg_left (by unfold d D; exact_mod_cast s.dist_le i k)
      (Nat.cast_nonneg q)) _

end
end Rudin.Distances.Arch
