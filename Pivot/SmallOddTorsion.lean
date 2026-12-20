module

public import Pivot.SmallSatRoots

@[expose] public section

/-!
# Odd torsion would survive every finite elimination round

The sign of the multiplier is unrestricted. For nonzero P killed by an
odd integer, its double is nonzero and killed by the same integer. The
homogeneous duplication theorem therefore gives an edge to another
surviving pair. No bounded-order theorem is used.
-/
set_option autoImplicit false
noncomputable section

namespace RudinEC
namespace SmallSat

variable {U V m : ℤ} {P : (E U V).Point}

/-- A nonidentity point killed by an odd multiplier must meet the
full finite test on its reduced pair of integers. -/
theorem torsion_candidate (hu : 0 < U) (hv : U < V)
    (hm : Odd m) (hp : P ≠ 0) (kill : m • P = 0) :
    Candidate U V (X P) (Z P) := by
  letI : (E U V).IsElliptic := elliptic hu hv
  have d := divs_of_odd hu hv P hm (by
    rw [kill, X_zero, Z_zero]
    exact ⟨one_dvd _, by simp, by simp⟩)
  have s (i : Fin 3) : IsSquare (K P i) := by
    have h := class_of_odd hu hv P hm i
    rwa [kill, K_zero, one_mul] at h
  have sz := square_Z hp (s 0)
  obtain ⟨a, b, c⟩ := weighted_three hp sz 1 1 1
    (by rw [Int.cast_one, one_mul]; exact s 0)
    (by rw [Int.cast_one, one_mul]; exact s 1)
    (by rw [Int.cast_one, one_mul]; exact s 2)
  have xp := first_pos hu hv (by decide : (0:ℤ) < 1) d a
  rw [one_mul] at a b c
  have h : X P + U*Z P ≤ U*(V-U) :=
    Int.le_of_dvd (mul_pos hu (sub_pos.mpr hv)) d.middle
  have zlt : Z P < V-U := by
    apply lt_of_not_ge
    intro bad
    exact (lt_add_of_pos_left (U*Z P) xp).not_ge
      (h.trans (mul_le_mul_of_nonneg_left bad hu.le))
  exact ⟨xp, Z_pos hp, zlt, Int.isCoprime_iff_gcd_eq_one.mp (prim P), d, a, sz, b, c⟩

lemma double_ne (hm : Odd m) (hp : P ≠ 0) (kill : m • P = 0) : P+P ≠ 0 := by
  intro dbl
  have fixed : m • P = P := odd_fixed hm (neg_eq_iff_add_eq_zero.mpr dbl)
  exact hp (fixed.symm.trans kill)

/-- A genuine point supplies the successor edge by cross multiplication. -/
lemma duplicate_edge (P : (E U V).Point) :
    edge U V (X P, Z P) (X (P+P), Z (P+P)) = true := by
  rw [edge, decide_eq_true_eq]
  exact cross (duplicate (rep P)) (rep (P+P))

theorem survives (hu : 0 < U) (hv : U < V) (hm : Odd m) (rounds : ℕ)
    (hp : P ≠ 0) (kill : m • P = 0) :
    (X P, Z P) ∈ survivors U V rounds := by
  induction rounds generalizing P with
  | zero =>
    exact (mem_initial hu hv).mpr (torsion_candidate hu hv hm hp kill)
  | succ k ih =>
    have nz := double_ne hm hp kill
    have eq : m • (P+P) = 0 := by rw [actAdd, kill, add_zero]
    rw [survivors]
    exact List.mem_filter.mpr ⟨ih (P:=P) hp kill, List.any_eq_true.mpr
      ⟨(X (P+P), Z (P+P)), ih (P:=P+P) nz eq, duplicate_edge P⟩⟩

end SmallSat

theorem noOddTorsion_of_check {U V : ℤ} (hu : 0 < U) (hv : U < V)
    (rounds : ℕ) (cert : SmallSat.freeCheck U V rounds = true) :
    RudinDescent.noOddTorsion (E U V).Point := by
  intro m P hm kill
  by_contra hp
  have h := SmallSat.survives hu hv hm rounds hp kill
  rw [SmallSat.freeCheck, decide_eq_true_eq] at cert
  rw [cert] at h
  exact List.not_mem_nil h

end RudinEC
