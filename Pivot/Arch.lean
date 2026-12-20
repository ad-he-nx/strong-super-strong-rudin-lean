module

public import Pivot.Edge

@[expose] public section
set_option autoImplicit false

noncomputable section
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Beal.Cyclic.Fiber
open Real
open scoped Classical
namespace RudinPivot


namespace Data

variable {q L : ℕ} (D : Data q L) {i j k l : Idx}

lemma absCast (z : ℤ) : |(z:ℝ)| = (z.natAbs:ℝ) := by
  rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]

lemma big (i : Idx) : (D.x i : ℝ) ≤ 2*(D.b:ℝ)*√(L:ℝ) := by
  have sz : (q:ℝ) < (D.b:ℝ)^2 := by exact_mod_cast D.sizes
  have l : 1 ≤ (L:ℝ) := by exact_mod_cast D.largePos
  have d : -(L:ℝ) ≤ (D.D i:ℝ) := by
    have h : |(D.D i:ℝ)| ≤ L := by rw [absCast]; exact_mod_cast D.small i
    exact (abs_le.mp h).1
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  linarith only [D.eqF (F:=ℝ) i, mul_le_mul_of_nonneg_left d (Nat.cast_nonneg (α:=ℝ) q),
    mul_le_mul_of_nonneg_right sz.le (Nat.cast_nonneg (α:=ℝ) L),
    mul_le_mul_of_nonneg_left l (sq_nonneg (D.b:ℝ)),sq_nonneg (D.b:ℝ)]

def bound (i j : Idx) := ((D.x i:ℝ)+(D.x j:ℝ))*√(L:ℝ)
def top := 6*(D.b:ℝ)^2*(L:ℝ)*√(L:ℝ)

lemma boundNN (i j : Idx) : 0 ≤ D.bound i j := by unfold bound; positivity

lemma boundSmall (hi : D.x i ≤ D.b) (hj : D.x j ≤ D.b) :
    D.bound i j ≤ 2*(D.b:ℝ)*√(L:ℝ) := by
  unfold bound
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  rw [two_mul]
  exact add_le_add (by exact_mod_cast hi) (by exact_mod_cast hj)

lemma boundBig (h : i ≠ j) : D.bound i j ≤ 3*(D.b:ℝ)*(L:ℝ) := by
  have g : 1 ≤ √(L:ℝ) := by
    simpa using Real.sqrt_le_sqrt (show (1:ℝ) ≤ L by exact_mod_cast D.largePos)
  have e : ((D.x i:ℝ)+(D.x j:ℝ)) ≤ 3*(D.b:ℝ)*√(L:ℝ) := by
    have le := mul_le_mul_of_nonneg_left g (Nat.cast_nonneg (α:=ℝ) D.b)
    rcases D.large i j h with hi|hj
    · linarith only [D.big j,le,show (D.x i:ℝ) ≤ D.b by exact_mod_cast hi]
    · linarith only [D.big i,le,show (D.x j:ℝ) ≤ D.b by exact_mod_cast hj]
  unfold bound
  refine (mul_le_mul_of_nonneg_right e (Real.sqrt_nonneg _)).trans ?_
  rw [mul_assoc _ (√(L:ℝ)), Real.mul_self_sqrt (by positivity)]

lemma matchTop (ij : i ≠ j) (kl : k ≠ l)
    (ik : i ≠ k) (il : i ≠ l) (jk : j ≠ k) (jl : j ≠ l) :
    D.bound i j * D.bound k l ≤ D.top := by
  have pair : (D.x i ≤ D.b ∧ D.x j ≤ D.b) ∨ (D.x k ≤ D.b ∧ D.x l ≤ D.b) := by
    by_cases h : D.x i ≤ D.b ∧ D.x j ≤ D.b
    · exact .inl h
    right
    rcases not_and_or.mp h with x|x
    · exact ⟨(D.large _ _ ik).resolve_left x,(D.large _ _ il).resolve_left x⟩
    · exact ⟨(D.large _ _ jk).resolve_left x,(D.large _ _ jl).resolve_left x⟩
  unfold top
  rcases pair with ⟨hi,hj⟩|⟨hk,hl⟩
  · exact (mul_le_mul (D.boundSmall hi hj) (D.boundBig kl) (D.boundNN ..)
      (by positivity)).trans (le_of_eq (by ring))
  exact (mul_le_mul (D.boundBig ij) (D.boundSmall hk hl) (D.boundNN ..)
    (by positivity)).trans (le_of_eq (by ring))

structure Height (x : ℂ) : Prop where
  up : ‖x‖ ≤ D.top
  lo : (D.b:ℝ)^4 ≤ ‖x‖ * D.top

variable {D}
lemma Height.neg {x : ℂ} (h : D.Height x) : D.Height (-x) := by
  constructor
  · rw [norm_neg]; exact h.up
  · rw [norm_neg]; exact h.lo

lemma Height.comp {x y : ℂ} (h : D.Height x) (g : D.Height y) :
    ‖x‖ ≤ (7*(L:ℝ)/2)^3 * ‖y‖ := by
  have square : D.top ^ 2 ≤ (7*(L:ℝ)/2)^3 * (D.b:ℝ)^4 := by
    unfold top
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    linarith only [show 0 ≤ (D.b:ℝ)^4 * (L:ℝ)^3 by positivity]
  have pb := D.pos
  have pl := D.largePos
  have t : 0 < D.top := by unfold top; positivity
  apply le_of_mul_le_mul_right _ t
  calc
    _ ≤ D.top^2 := by rw [sq]; exact mul_le_mul_of_nonneg_right h.up t.le
    _ ≤ (7*(L:ℝ)/2)^3 * (D.b:ℝ)^4 := square
    _ ≤ _ := by rw [mul_assoc _ ‖y‖]; exact mul_le_mul_of_nonneg_left g.lo (by positivity)

variable {d : Idx → ℂ}

lemma Roots.archRoot (hd : D.Roots d) (i : Idx) : ‖d i‖ ≤ √(L:ℝ) := by
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (by positivity)
  rw [← norm_pow,hd i,Complex.norm_intCast,absCast,Real.sq_sqrt (by positivity)]
  exact_mod_cast D.small i

lemma Roots.archTerms (hd : D.Roots d) (i j : Idx) :
    ‖(D.x i:ℂ)*d j‖ + ‖(D.x j:ℂ)*d i‖ ≤ D.bound i j := by
  rw [bound,add_mul,norm_mul,norm_mul,Complex.norm_natCast,Complex.norm_natCast]
  exact add_le_add (mul_le_mul_of_nonneg_left (hd.archRoot j) (by positivity))
    (mul_le_mul_of_nonneg_left (hd.archRoot i) (by positivity))

lemma Roots.archProd (hd : D.Roots d) (ij : i ≠ j) :
    (D.b:ℝ)^2 ≤ ‖D.edge d i j‖ * ‖D.mate d i j‖ := by
  rw [← norm_mul,hd.prod,norm_mul,norm_pow,Complex.norm_natCast,Complex.norm_intCast,absCast]
  have h : 1 ≤ ((D.D j-D.D i).natAbs:ℝ) := by
    exact_mod_cast Int.natAbs_pos.mpr (D.sep_ne ij)
  exact le_mul_of_one_le_right (by positivity) h

lemma Roots.archPair (hd : D.Roots d) (ij : i ≠ j) (kl : k ≠ l)
    (ik : i ≠ k) (il : i ≠ l) (jk : j ≠ k) (jl : j ≠ l) :
    D.Height (D.edge d i j * D.edge d k l) := by
  have upper := D.matchTop ij kl ik il jk jl
  constructor
  · rw [norm_mul]
    exact (mul_le_mul ((norm_sub_le ..).trans (hd.archTerms i j))
      ((norm_sub_le ..).trans (hd.archTerms k l)) (norm_nonneg _) (D.boundNN ..)).trans upper
  rw [norm_mul, show (D.b:ℝ)^4 = (D.b:ℝ)^2*(D.b:ℝ)^2 by ring]
  refine (mul_le_mul (hd.archProd ij) (hd.archProd kl) (by positivity) (by positivity)).trans ?_
  rw [mul_mul_mul_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (mul_le_mul ((norm_add_le ..).trans (hd.archTerms i j))
    ((norm_add_le ..).trans (hd.archTerms k l)) (norm_nonneg _) (D.boundNN ..)).trans upper

lemma Roots.arch {d : Idx → Qbar} (hd : D.Roots d) (σ : Qbar →+* ℂ) (k : Fin 3) :
    ((D.row d).rot k).Arch σ (7*(L:ℝ)/2) := by
  have hu : D.Height (σ (D.u d)) := by
    rw [mapU,u]
    apply (hd.map σ).archPair <;> decide
  have hv : D.Height (σ (D.v d)) := by
    rw [mapV,v]
    apply Height.neg
    apply (hd.map σ).archPair <;> decide
  have ht : D.Height (σ (D.t d)) := by
    rw [mapT,t]
    apply (hd.map σ).archPair <;> decide
  obtain rfl|rfl|rfl : k=0 ∨ k=1 ∨ k=2 := by omega
  · exact ⟨hu.comp hv,hu.comp ht,hv.comp hu,hv.comp ht⟩
  · exact ⟨hv.comp ht,hv.comp hu,ht.comp hv,ht.comp hu⟩
  · exact ⟨ht.comp hu,ht.comp hv,hu.comp ht,hu.comp hv⟩

end Data
end RudinPivot
