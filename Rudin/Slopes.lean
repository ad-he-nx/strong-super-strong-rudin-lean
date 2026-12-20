/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Offsets

@[expose] public section


/-! A complex realization of the four slopes. The equation for their
squares is invariant under every independent choice of signs. -/
namespace Rudin.Distances
open Complex

def Slopes (s : Shape) (i : Fin 3) (q A : ℕ) (z : Fin 4 → ℂ) : Prop :=
  ∀ j, (z j)^2*(s.delta i j:ℂ) = s.sample i q A j

variable {s : Shape} {i : Fin 3} {q A : ℕ} {z : Fin 4 → ℂ}

theorem Shape.delta_left (s : Shape) (i : Fin 3) (j : Fin 4) (h : j.val ≤ i.val) :
    (s.delta i j:ℂ) = -(s.dist i j:ℂ) := by
  have he : s.delta i j = -(s.dist i j:ℤ) := by
    have := s.left i j h
    unfold Shape.delta
    omega
  rw [he]; push_cast; rfl

theorem Shape.delta_right (s : Shape) (i : Fin 3) (j : Fin 4) (h : i.val < j.val) :
    (s.delta i j:ℂ) = (s.dist i j:ℂ) := by
  have he : s.delta i j = (s.dist i j:ℤ) := by
    have := s.right i j h
    unfold Shape.delta
    omega
  rw [he]; push_cast; rfl

noncomputable def axisRoots (s : Shape) (i : Fin 3) (q A : ℕ) (j : Fin 4) : ℂ :=
  (if j.val ≤ i.val then I else 1) * (Real.sqrt ((s.sample i q A j:ℝ)/s.dist i j):ℂ)

theorem axis_slopes (s : Shape) (i : Fin 3) (q A : ℕ) :
    Slopes s i q A (axisRoots s i q A) := by
  intro j
  have hp := s.dist_pos i j
  have hh : (Real.sqrt ((s.sample i q A j:ℝ)/s.dist i j):ℂ)^2*(s.dist i j:ℂ)
      = s.sample i q A j := by
    have he := congrArg (fun x : ℝ => (x:ℂ)) (show
        Real.sqrt ((s.sample i q A j:ℝ)/s.dist i j)^2*(s.dist i j:ℝ) = s.sample i q A j by
      rw [Real.sq_sqrt (by positivity),div_mul_cancel₀ _ (by positivity)])
    push_cast at he
    exact he
  rw [axisRoots,mul_pow]
  split
  next h => rw [I_sq,s.delta_left i j h]; linear_combination hh
  next h => rw [one_pow,one_mul,s.delta_right i j (by omega),hh]

namespace Slopes

theorem signed (h : Slopes s i q A z) (e : Fin 4 → Bool) :
    Slopes s i q A (fun j => if e j then -z j else z j) := by
  intro j
  dsimp only
  split <;> simpa using h j

theorem size (h : Slopes s i q A z) (j : Fin 4) :
    normSq (z j)*(s.dist i j:ℝ) = s.sample i q A j := by
  have hh := congrArg (fun w : ℂ => ‖w‖) (h j)
  rcases le_or_gt j.val i.val with he|he
  · rw [s.delta_left i j he] at hh
    simpa only [norm_mul,norm_pow,Complex.sq_norm,Complex.norm_natCast,norm_neg] using hh
  · rw [s.delta_right i j he] at hh
    simpa only [norm_mul,norm_pow,Complex.sq_norm,Complex.norm_natCast] using hh

theorem ne_zero (h : Slopes s i q A z) (ha : 0 < A) (j : Fin 4) : z j ≠ 0 := by
  have hh := h.size j
  intro he
  rw [he,map_zero,zero_mul] at hh
  have hp : 0 < s.sample i q A j := Nat.add_pos_left ha _
  exact (by positivity : 0 < (s.sample i q A j:ℝ)).ne' hh.symm

theorem centered (h : Slopes s i q A z) (j : Fin 4) :
    ((z j)^2-q)*(s.delta i j:ℂ) = s.value q A i := by
  rw [sub_mul,h j,Shape.delta,Shape.sample,Shape.value]
  push_cast
  ring

theorem separate (h : Slopes s i q A z) (ha : 0 < A) {j k : Fin 4} (hne : j ≠ k) :
    (z j)^2 ≠ (z k)^2 := by
  have hp := s.val_pos q ha i
  have hn : (z j)^2-(q:ℂ) ≠ 0 := left_ne_zero_of_mul
    (by rw [h.centered]; exact_mod_cast hp.ne' : ((z j)^2-q)*(s.delta i j:ℂ) ≠ 0)
  intro he
  have hh : (s.delta i j:ℂ) = (s.delta i k:ℂ) := by
    apply mul_left_cancel₀ hn
    rw [h.centered,he,h.centered]
  have he' : s.delta i j = s.delta i k := by exact_mod_cast hh
  unfold Shape.delta at he'
  exact hne ((s.ordered i).injective (by omega))

theorem injective (h : Slopes s i q A z) (ha : 0 < A) : Function.Injective z := by
  intro j k he
  by_contra hn
  exact h.separate ha hn (by rw [he])

end Slopes
end Rudin.Distances
