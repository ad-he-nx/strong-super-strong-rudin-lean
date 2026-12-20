module

public import Pivot.DetChoice
public import Pivot.OddMiddleBudget

@[expose] public section

/-! PT6's integral square matrix and priority exchange. -/
set_option autoImplicit false
noncomputable section
namespace RudinOddMiddle
open Matrix RudinShort
open RudinDet (signZ signZ_real)

variable {K R a : ℕ}

def row (r : Marks K R a) : RudinDet.Tag K R → Fin K → ℤ
  | .root j => fun i => (r.x i : ℤ) * (r.n i : ℤ) ^ j.val
  | .prime p => fun i => signZ (r.chart.bit p.val i)
  | .constant => fun _ => 1
  | .unit i => fun j => if i = j then 1 else 0

def table (r : Marks K R a) (f : Fin K → RudinDet.Tag K R) : Matrix (Fin K) (Fin K) ℤ :=
  Matrix.of (fun i => row r (f i))

theorem table_unit (r : Marks K R a) : table r RudinDet.Tag.unit = 1 := by
  ext i j
  rw [Matrix.one_apply]
  rfl

theorem table_update (r : Marks K R a) (f : Fin K → RudinDet.Tag K R)
    (i : Fin K) (v : RudinDet.Tag K R) :
    table r (Function.update f i v) = (table r f).updateRow i (row r v) := by
  ext j k
  by_cases e : j = i
  · subst j
    rw [Matrix.updateRow_self]
    simp only [table,Matrix.of_apply,Function.update_self]
  rw [Matrix.updateRow_ne e]
  simp only [table,Matrix.of_apply,Function.update_of_ne e]

structure Pack (r : Marks K R a) where
  f : Fin K → RudinDet.Tag K R
  nz : (table r f).det ≠ 0
  exchange : ∀ (i : Fin K) (v : RudinDet.Tag K R), (f i).priority < v.priority →
    ((table r f).updateRow i (row r v)).det = 0

theorem pack_exists (r : Marks K R a) : Nonempty (Pack r) := by
  classical
  let good := Finset.univ.filter (fun f : Fin K → RudinDet.Tag K R => (table r f).det ≠ 0)
  have some : good.Nonempty := by
    refine ⟨RudinDet.Tag.unit,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
    rw [table_unit, Matrix.det_one]
    exact one_ne_zero
  let merit (f : Fin K → RudinDet.Tag K R) := ∑ i, (f i).priority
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

theorem coeff_vanish (k : Fin K) (v : RudinDet.Tag K R) (less : (s.f k).priority < v.priority) :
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
  have tag : s.f i = RudinDet.Tag.unit (s.addr i) := by
    have h := s.slot_spec.mp hi
    unfold addr
    cases he : s.f i <;> simp [he,RudinDet.Tag.marker,RudinDet.Tag.priority] at h ⊢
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

end RudinOddMiddle
