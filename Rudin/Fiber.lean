/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.PadicOrder

@[expose] public section


/-! Slope realizations over arbitrary characteristic-zero fields and
the local identity obtained by multiplying the two signed differences. -/
namespace Rudin.Distances.Local
noncomputable section

variable {F : Type*} [Field F] [CharZero F] {s : Shape} {q A p : ℕ} {i : Fin 3}

structure Fiber (s : Shape) (i : Fin 3) (q A p : ℕ) (F : Type*) [Field F] [CharZero F]
    extends Order p F where
  valid : Valid s q A
  z : Fin 4 → F
  eq : ∀ j, (z j)^2*(s.delta i j:F) = s.sample i q A j

namespace Fiber
variable (v : Fiber s i q A p F)

def root (e : Choice) (j : Fin 4) := if e j then -v.z j else v.z j

theorem sq_root (e : Choice) (j : Fin 4) : (v.root e j)^2 = (v.z j)^2 := by
  unfold root; split <;> ring

theorem square (e : Choice) (j : Fin 4) :
    (v.root e j)^2*(s.delta i j:F) = s.sample i q A j := by rw [v.sq_root,v.eq]

theorem center_eq (e : Choice) (j : Fin 4) :
    ((v.root e j)^2-(q:F))*(s.delta i j:F) = s.value q A i := by
  rw [sub_mul,v.square e j,Shape.delta,Shape.sample,Shape.value]
  push_cast
  ring

theorem prod_eq (e : Choice) {j k : Fin 4} (hj : j < k) :
    (v.root e j-v.root e k)*(v.root e j+v.root e k)*(s.delta i j:F)*s.delta i k =
      (s.value q A i:F)*s.separation i j k := by
  have he : (s.delta i k:F) - s.delta i j = s.separation i j k := by
    unfold Shape.delta Shape.separation
    rw [Nat.cast_sub (s.ordered i hj).le]
    push_cast
    ring
  rw [←he]
  linear_combination (s.delta i k:F)*(v.center_eq e j) - (s.delta i j:F)*(v.center_eq e k)

include v in
theorem sample_pos (j : Fin 4) : 0 < s.sample i q A j := Nat.add_pos_left v.valid.positive _

include v in
theorem sample_ne (j : Fin 4) : (s.sample i q A j:F) ≠ 0 := by
  exact_mod_cast (v.sample_pos j).ne'

theorem root_ne (e : Choice) (j : Fin 4) : v.root e j ≠ 0 := by
  intro he
  have hh := v.square e j
  rw [he,zero_pow (by decide : 2 ≠ 0),zero_mul] at hh
  exact v.sample_ne j hh.symm

theorem par_ne (e : Choice) {j k : Fin 4} (hj : j < k) :
    v.root e j ≠ v.root e k ∧ v.root e j + v.root e k ≠ 0 := by
  have hh := v.prod_eq e hj
  have h₁ : (s.value q A i:F) ≠ 0 := by exact_mod_cast (s.val_pos q v.valid.positive i).ne'
  have h₂ : (s.separation i j k:F) ≠ 0 := by exact_mod_cast (Arch.sep_pos s i hj).ne'
  have h₃ := mul_ne_zero h₁ h₂
  rw [←hh] at h₃
  have h₄ := left_ne_zero_of_mul (left_ne_zero_of_mul h₃)
  exact ⟨sub_ne_zero.mp (left_ne_zero_of_mul h₄),right_ne_zero_of_mul h₄⟩

theorem delta_ne (s : Shape) (i : Fin 3) (j : Fin 4) : s.delta i j ≠ 0 := by
  have := s.dist_pos i j
  unfold Shape.dist at this
  omega

theorem delta_cast (s : Shape) (i : Fin 3) (j : Fin 4) : (s.delta i j:F) ≠ 0 := by
  exact_mod_cast delta_ne s i j

theorem delta_order (j : Fin 4) : v.val (s.delta i j:F) = arm s i p j :=
  v.int _ (delta_ne s i j)

theorem root_order (e : Choice) (j : Fin 4) :
    2*v.val (v.root e j) + arm s i p j = ord p (s.sample i q A j) := by
  have hh := congrArg v.val (v.square e j)
  rw [v.mul (pow_ne_zero _ (v.root_ne _ _)) (delta_cast s i j),v.sq_val (v.root_ne _ _),
    v.delta_order,v.nat _ (v.sample_pos j)] at hh
  exact hh

theorem centered_order (e : Choice) (j : Fin 4) :
    v.val ((v.root e j)^2-(q:F)) + arm s i p j = center s i q A p := by
  have he := v.center_eq e j
  have hn : (v.root e j)^2-(q:F) ≠ 0 := left_ne_zero_of_mul
    (by rw [he]; exact_mod_cast (s.val_pos q v.valid.positive i).ne' :
      ((v.root e j)^2-(q:F))*(s.delta i j:F) ≠ 0)
  have hh := congrArg v.val he
  rw [v.mul hn (delta_cast s i j),v.delta_order,v.nat _ (s.val_pos q v.valid.positive i)] at hh
  exact hh

theorem diff_order (e : Choice) {j k : Fin 4} (hj : j < k) :
    v.val (v.root e j-v.root e k)+v.val (v.root e j+v.root e k) +
      arm s i p j + arm s i p k = center s i q A p + gap s i p j k := by
  obtain ⟨hd,hs⟩ := v.par_ne e hj
  have hh := congrArg v.val (v.prod_eq e hj)
  have hp := mul_ne_zero (sub_ne_zero.mpr hd) hs
  have h₁ : (s.value q A i:F) ≠ 0 := by exact_mod_cast (s.val_pos q v.valid.positive i).ne'
  have h₂ : (s.separation i j k:F) ≠ 0 := by exact_mod_cast (Arch.sep_pos s i hj).ne'
  rw [v.mul (mul_ne_zero hp (delta_cast s i j)) (delta_cast s i k),
    v.mul hp (delta_cast s i j),v.mul (sub_ne_zero.mpr hd) hs,v.delta_order,v.delta_order,
    v.mul h₁ h₂,v.nat _ (s.val_pos q v.valid.positive i),v.nat _ (Arch.sep_pos s i hj)] at hh
  exact hh

end Fiber
end
end Rudin.Distances.Local
