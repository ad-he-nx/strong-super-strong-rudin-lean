module

public import Pivot.WindowJoin
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
D2. An elementary sum of squares bound on the number of coordinate
rows in an extremal determinant, subtracting one vector at a time.
-/
set_option autoImplicit false
noncomputable section
namespace RudinDet
variable {ι : Type*} [Fintype ι]

def pairs (v w : ι → ℝ) := ∑ i, v i * w i
def mass (v : ι → ℝ) := ∑ i, (v i)^2
def energy (E : ι → ι → ℝ) := ∑ i, mass (E i)

theorem pairs_self (v : ι → ℝ) : pairs v v = mass v := by
  simp only [pairs,mass,sq]

theorem pairs_comm (v w : ι → ℝ) : pairs v w = pairs w v := by
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem pairs_right (u v w : ι → ℝ) (c : ℝ) :
    pairs u (fun i => v i + c * w i) = pairs u v + c * pairs u w := by
  unfold pairs
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem pairs_left (u v w : ι → ℝ) (c : ℝ) :
    pairs (fun i => v i + c * w i) u = pairs v u + c * pairs w u := by
  rw [pairs_comm, pairs_right, pairs_comm u v,pairs_comm u w]

theorem mass_update (v w : ι → ℝ) (c : ℝ) :
    mass (fun i => v i + c*w i) =
      mass v + 2*c*pairs v w + c^2*mass w := by
  unfold mass pairs
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem mass_pos {v : ι → ℝ} {i : ι} (p : v i ≠ 0) : 0 < mass v := by
  exact (sq_pos_of_ne_zero p).trans_le
    (Finset.single_le_sum (f := fun j => (v j)^2)
      (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i))

theorem mass_nonneg (v : ι → ℝ) : 0 ≤ mass v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

def cut (E : ι → ι → ℝ) (z : ℝ) (v : ι → ℝ) (i j : ι) :=
  E i j + (z*v i/mass v) * v j

def away (u v : ι → ℝ) (i : ι) := u i + (-(pairs v u)/mass v)*v i

theorem cut_step {E : ι → ι → ℝ} {z : ℝ} {v : ι → ℝ}
    (nz : mass v ≠ 0) (hv : ∀ i, pairs (E i) v = -z * v i) :
    energy (cut E z v) = energy E - z^2 := by
  have row (i : ι) : mass (cut E z v i) = mass (E i) - (z^2/mass v)*(v i)^2 := by
    unfold cut
    rw [mass_update,hv]
    field_simp
    ring
  unfold energy
  simp_rw [row]
  rw [Finset.sum_sub_distrib,← Finset.mul_sum]
  change _ - (z^2/mass v)*mass v = _
  rw [div_mul_cancel₀ _ nz]

theorem cut_eigen {E : ι → ι → ℝ} {z : ℝ} {u v : ι → ℝ}
    (nz : mass v ≠ 0) (hv : ∀ i, pairs (E i) v = -z * v i)
    (hu : ∀ i, pairs (E i) u = -z * u i) (i : ι) :
    pairs (cut E z v i) (away u v) = -z * away u v i := by
  have orth : pairs v (away u v) = 0 := by
    unfold away
    rw [pairs_right,pairs_self, div_mul_cancel₀ _ nz]
    ring
  unfold cut
  rw [pairs_left,orth,mul_zero,add_zero]
  unfold away
  rw [pairs_right,hu,hv]
  ring

theorem slot_energy [DecidableEq ι] (I : Finset ι) (r : ι → ι)
    {z d : ℝ} (nd : d ≠ 0) (E v : ι → ι → ℝ)
    (diag : ∀ i ∈ I, ∀ j ∈ I, v i (r j) = if i = j then d else 0)
    (eig : ∀ k ∈ I, ∀ i, pairs (E i) (v k) = -z * v k i) :
    (I.card : ℝ) * z^2 ≤ energy E := by
  induction I using Finset.induction_on generalizing E v with
  | empty =>
    simp only [Finset.card_empty,Nat.cast_zero,zero_mul]
    exact Finset.sum_nonneg fun i _ => mass_nonneg (E i)
  | @insert k I hk ih =>
    have mk := Finset.mem_insert_self k I
    have add {j : ι} (hj : j ∈ I) : j ∈ insert k I := Finset.mem_insert.mpr (.inr hj)
    have non : v k (r k) ≠ 0 := by rw [diag k mk k mk,ite_eq_left rfl]; exact nd
    have nz := (mass_pos non).ne'
    have de : ∀ i ∈ I, ∀ j ∈ I, away (v i) (v k) (r j) = if i = j then d else 0 := by
      intro i hi j hj
      have h : k ≠ j := fun e => hk (e.symm ▸ hj)
      rw [away,diag k mk j (add hj),ite_eq_right h,mul_zero,add_zero]
      exact diag i (add hi) j (add hj)
    have ee : ∀ j ∈ I, ∀ i, pairs (cut E z (v k) i) (away (v j) (v k)) =
        -z * away (v j) (v k) i :=
      fun j hj => cut_eigen nz (eig k mk) (eig j (add hj))
    have bound := ih (cut E z (v k)) (fun i => away (v i) (v k)) de ee
    rw [cut_step nz (eig k mk)] at bound
    rw [Finset.card_insert_of_notMem hk, Nat.cast_add, Nat.cast_one]
    linarith only [bound]

end RudinDet
