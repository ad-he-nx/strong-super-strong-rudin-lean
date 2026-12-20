/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.ProfileRate
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section


/-! Integration with density du/u² on positive intervals. -/
namespace Rudin.Profile
open Real MeasureTheory intervalIntegral
noncomputable section

def integrate (l u : ℝ) (f : ℝ → ℝ) : ℝ := ∫ x in l..u, f x / x^2

variable {l m u : ℝ} {f g : ℝ → ℝ}

theorem pos_on (hl : 0 < l) (hu : 0 < u) {x : ℝ} (hx : x ∈ Set.uIcc l u) : 0 < x :=
  (lt_min hl hu).trans_le hx.1

theorem finite (hl : 0 < l) (hu : 0 < u) (hf : Continuous f) :
    IntervalIntegrable (fun x => f x/x^2) volume l u :=
  (hf.continuousOn.div (continuousOn_id.pow 2)
    (fun _ hx => pow_ne_zero 2 (pos_on hl hu hx).ne')).intervalIntegrable

theorem split (hl : 0 < l) (hm : 0 < m) (hu : 0 < u) (hf : Continuous f) :
    integrate l u f = integrate l m f + integrate m u f :=
  (integral_add_adjacent_intervals (finite hl hm hf) (finite hm hu hf)).symm

theorem integral_eq (h : l ≤ u) (he : ∀ x, l ≤ x → x ≤ u → f x = g x) :
    integrate l u f = integrate l u g := by
  apply integral_congr
  rw [Set.uIcc_of_le h]
  intro x hx
  dsimp only
  rw [he x hx.1 hx.2]

theorem monotone (hl : 0 < l) (hu : l ≤ u) (hf : Continuous f) (hg : Continuous g)
    (he : ∀ x, l ≤ x → x ≤ u → f x ≤ g x) : integrate l u f ≤ integrate l u g := by
  have hp := hl.trans_le hu
  exact integral_mono_on hu (finite hl hp hf) (finite hl hp hg)
    (fun x hx => div_le_div_of_nonneg_right (he x hx.1 hx.2) (sq_nonneg _))

theorem difference (hl : 0 < l) (hu : 0 < u) (hf : Continuous f) (hg : Continuous g) :
    integrate l u (fun x => f x-g x) = integrate l u f - integrate l u g := by
  unfold integrate
  simp only [sub_div]
  exact integral_sub (finite hl hu hf) (finite hl hu hg)

theorem multiple (r : ℝ) (l u : ℝ) (f : ℝ → ℝ) :
    integrate l u (fun x => r*f x) = r*integrate l u f := by
  unfold integrate
  simp only [mul_div_assoc]
  exact integral_const_mul _ _

theorem constant (hl : 0 < l) (hu : 0 < u) (r : ℝ) :
    integrate l u (fun _ => r) = r*(1/l-1/u) := by
  have hn : (0:ℝ) ∉ Set.uIcc l u := fun h => (lt_irrefl _) (pos_on hl hu h)
  have he := integral_zpow (a:=l) (b:=u) (n:=-2) (Or.inr ⟨by decide,hn⟩)
  norm_num [zpow_neg] at he
  unfold integrate
  simp only [div_eq_mul_inv]
  rw [intervalIntegral.integral_const_mul]
  congr 1
  rw [he]; ring

theorem linear (hl : 0 < l) (hu : 0 < u) (r : ℝ) :
    integrate l u (fun x => r*x) = r*log (u/l) := by
  rw [multiple r l u (fun x => x)]
  congr 1
  rw [←integral_inv_of_pos hl hu]
  apply integral_congr
  intro x hx
  have := pos_on hl hu hx
  dsimp only
  field_simp

theorem mass_integral : integrate 1 T (fun _ => 1) + integrate a b (fun _ => 1) = R := by
  rw [constant (by norm_num) (by norm_num [T]),constant (by norm_num [a]) (by norm_num [b])]
  unfold R
  ring

end
end Rudin.Profile
