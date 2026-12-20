module

public import Pivot.SmallIntegral
public import Pivot.SmallDupSize
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! From integral homogeneous representatives to the signed reduced pair. -/

set_option autoImplicit false
noncomputable section
namespace RudinEC

variable {U V c d : ℤ} {P : (E U V).Point}

lemma rep_nonzero (r : Rep P c d) : c ≠ 0 ∨ d ≠ 0 := by
  obtain ⟨v,hv,e,f⟩ := r
  by_contra! zero
  rw [zero.1, Int.cast_zero] at e
  rw [zero.2, Int.cast_zero] at f
  have z := (mul_eq_zero.mp e.symm).resolve_left hv
  have w := (mul_eq_zero.mp f.symm).resolve_left hv
  apply P.xRep_ne_zero
  funext i
  fin_cases i
  · exact z
  · exact w

lemma rep_scale (r : Rep P c d) :
    ∃ g : ℤ, g ≠ 0 ∧ c = g*X P ∧ d = g*Z P := by
  obtain ⟨m,n,w⟩ := prim P
  have e := cross r (rep P)
  have b : c = (m*c+n*d)*X P := by linear_combination n*e-c*w
  have a : d = (m*c+n*d)*Z P := by linear_combination -m*e-d*w
  refine ⟨_,?_,b,a⟩
  intro z
  obtain q|q := rep_nonzero r
  · exact q (by simpa only [z,zero_mul] using b)
  exact q (by simpa only [z,zero_mul] using a)

lemma rep_scale_pos (r : Rep P c d) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    0 ≤ X P ∧ ∃ g : ℤ, 1 ≤ g ∧ c = g*X P ∧ d = g*Z P := by
  obtain ⟨g,nz,m,n⟩ := rep_scale r
  have gp : 0 < g := by
    rcases eq_or_ne P 0 with h|h
    · rw [h,X_zero,mul_one] at m
      omega
    by_contra! bad
    exact (not_lt_of_ge hd) (n.symm ▸ mul_neg_of_neg_of_pos (lt_of_le_of_ne bad nz) (Z_pos h))
  exact ⟨nonneg_of_mul_nonneg_right (m ▸ hc) gp,g,by omega,m,n⟩

lemma height_dup_bounds (u : 0 < U) (v : U < V) (l : V < 4096) (h : 0 ≤ X P) :
    0 ≤ X (P+P) ∧
    (max (X P) (Z P))^4 ≤ 2^200 * max (X (P+P)) (Z (P+P)) ∧
    max (X (P+P)) (Z (P+P)) ≤ 2^200 * (max (X P) (Z P))^4 := by
  have hn : 0 ≤ xNum U V (X P) (Z P) (X P) (Z P) := sq_nonneg _
  have z := Z_nonneg P
  have hd : 0 ≤ denom U V (X P) (Z P) := by
    have := u.trans v
    unfold denom
    positivity
  obtain ⟨hnew,g,one,c,d⟩ := rep_scale_pos (duplicate (rep P)) hn hd
  refine ⟨hnew,generic_dup_bound u v l h z (prim P) one ⟨_,c⟩ ⟨_,d⟩
    (hnew.trans (le_max_left ..)) ?_⟩
  change max (xNum U V (X P) (Z P) (X P) (Z P)) (denom U V (X P) (Z P)) = _
  rw [c,d,mul_max_of_nonneg _ _ (by omega : 0 ≤ g)]

end RudinEC
