module

public import Pivot.DetTriangle
public import Pivot.DetEnergy
public import Pivot.MiddleBudget
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Tactic.DeriveFintype

@[expose] public section

/-!
D1. Choose a full integer matrix by maximizing a sum of small priorities.
The resulting determinant need not contain every polynomial label.
-/
set_option autoImplicit false
noncomputable section
namespace RudinDet
open Matrix RudinMiddle RudinShort
variable {K R a : ℕ}

inductive Tag (K R : ℕ) where
  | root (j : Fin 9)
  | prime (p : {p : ℕ // p ∈ R.primeFactors})
  | constant
  | unit (i : Fin K)
  deriving DecidableEq, Fintype

namespace Tag

def priority : Tag K R → ℕ
  | root _ => 2
  | prime _ | constant => 1
  | unit _ => 0

def expNum : Tag K R → Fin 9
  | root j => j
  | _ => 0

def key : Tag K R → ℕ
  | prime p => p.val
  | constant => 1
  | _ => 0

def marker (base : Fin K) : Tag K R → Fin K
  | unit i => i
  | _ => base

end Tag

def signZ (b : Bool) : ℤ := if b then 1 else -1

theorem signZ_sq (b : Bool) : signZ b * signZ b = 1 := by
  cases b <;> norm_num [signZ]

theorem signZ_real (b : Bool) : ((signZ b : ℤ) : ℝ) = RudinShort.val b := by
  cases b <;> norm_num [signZ,val]

def row (r : Marks K R a) : Tag K R → Fin K → ℤ
  | .root j => fun i => (r.x i : ℤ) * (r.n i : ℤ) ^ j.val
  | .prime p => fun i => signZ (r.chart.bit p.val i)
  | .constant => fun _ => 1
  | .unit i => fun j => if i = j then 1 else 0

def table (r : Marks K R a) (f : Fin K → Tag K R) : Matrix (Fin K) (Fin K) ℤ :=
  Matrix.of (fun i => row r (f i))

theorem table_unit (r : Marks K R a) : table r Tag.unit = 1 := by
  ext i j
  rw [Matrix.one_apply]
  rfl

theorem table_update (r : Marks K R a) (f : Fin K → Tag K R)
    (i : Fin K) (v : Tag K R) :
    table r (Function.update f i v) = (table r f).updateRow i (row r v) := by
  ext j k
  by_cases e : j = i
  · subst j
    rw [Matrix.updateRow_self]
    simp only [table,Matrix.of_apply,Function.update_self]
  rw [Matrix.updateRow_ne e]
  simp only [table,Matrix.of_apply,Function.update_of_ne e]

structure Pack (r : Marks K R a) where
  f : Fin K → Tag K R
  nz : (table r f).det ≠ 0
  exchange : ∀ (i : Fin K) (v : Tag K R), (f i).priority < v.priority →
    ((table r f).updateRow i (row r v)).det = 0

theorem pack_exists (r : Marks K R a) : Nonempty (Pack r) := by
  classical
  let good := Finset.univ.filter (fun f : Fin K → Tag K R => (table r f).det ≠ 0)
  have some : good.Nonempty := by
    refine ⟨Tag.unit,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
    rw [table_unit, Matrix.det_one]
    exact one_ne_zero
  let merit (f : Fin K → Tag K R) := ∑ i, (f i).priority
  obtain ⟨f,hf,hm⟩ := good.exists_max_image merit some
  refine ⟨f,(Finset.mem_filter.mp hf).2,?_⟩
  intro i v h
  by_contra nz
  rw [← table_update] at nz
  have hx := hm (Function.update f i v)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,nz⟩)
  apply hx.not_gt
  unfold merit
  refine Finset.sum_lt_sum ?_ ⟨i,Finset.mem_univ _,?_⟩
  · intro j _
    by_cases e : j = i
    · subst j
      simpa only [Function.update_self] using h.le
    rw [Function.update_of_ne e]
  · simpa only [Function.update_self] using h

namespace Pack
variable {r : Marks K R a} (s : Pack r)

abbrev A := table r s.f

theorem injective : Function.Injective s.f := by
  intro i j eq
  by_contra ne
  apply s.nz
  exact Matrix.det_zero_of_row_eq ne
    (show table r s.f i = table r s.f j by change row r (s.f i) = row r (s.f j); rw [eq])

def cof (k : Fin K) (i : Fin K) : ℤ := (s.Aᵀ).adjugate k i

theorem cofactor (k : Fin K) (w : Fin K → ℤ) :
    (∑ i, s.cof k i * w i) = (s.A.updateRow k w).det := by
  rw [← Matrix.cramer_transpose_apply, Matrix.cramer_eq_adjugate_mulVec]
  rfl

theorem coeff_row (k i : Fin K) :
    (∑ j, s.cof k j * s.A i j) = if k = i then s.A.det else 0 := by
  rw [s.cofactor, ← Matrix.cramer_transpose_apply, Matrix.cramer_transpose_row_self,
    Pi.single_apply]

theorem coeff_vanish (k : Fin K) (v : Tag K R) (less : (s.f k).priority < v.priority) :
    (∑ i, s.cof k i * row r v i) = 0 := by
  rw [s.cofactor]
  exact s.exchange k v less

def vec (k i : Fin K) : ℝ := s.cof k i
def addr (j : Fin K) := (s.f j).marker r.lo
def slots (t : ℕ) := Finset.univ.filter fun i => (s.f i).priority = t

theorem slot_spec {i : Fin K} {t : ℕ} : i ∈ s.slots t ↔ (s.f i).priority = t := by
  simp [slots]

theorem addr_spec (k i : Fin K) (hi : i ∈ s.slots 0) :
    s.vec k (s.addr i) = if k = i then (s.A.det : ℝ) else 0 := by
  have tag : s.f i = Tag.unit (s.addr i) := by
    have h := s.slot_spec.mp hi
    unfold addr
    cases he : s.f i <;> simp [he,Tag.marker,Tag.priority] at h ⊢
  have f := s.coeff_row k i
  change (∑ j, s.cof k j * row r (s.f i) j) = _ at f
  rw [tag] at f
  simp only [row, mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true] at f
  unfold vec
  rw [f]
  split <;> simp

theorem vec_zero {k : Fin K} (h : k ∈ s.slots 0) :
    (∑ i, s.vec k i) = 0 := by
  have f := s.coeff_vanish k .constant (by rw [s.slot_spec.mp h]; exact Nat.zero_lt_one)
  simp only [row,mul_one] at f
  unfold vec
  exact_mod_cast f

theorem vec_prime {k : Fin K} (h : k ∈ s.slots 0) {p : ℕ} (hp : p ∈ R.primeFactors) :
    (∑ i, r.chart.sign p i * s.vec k i) = 0 := by
  have f := s.coeff_vanish k (.prime ⟨p,hp⟩) (by rw [s.slot_spec.mp h]; exact Nat.zero_lt_one)
  have g := congrArg (fun x : ℤ => (x:ℝ)) f
  simp only [Int.cast_sum,Int.cast_mul,row,signZ_real,Int.cast_zero] at g
  simpa only [vec,Chart.sign,mul_comm] using g

end Pack
end RudinDet
