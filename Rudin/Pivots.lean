/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Correction

@[expose] public section


/-! The two isolated orders. Integrate the first on the whole
interval and replace it by the second on the middle interval. -/
namespace Rudin.Profile
open Real
noncomputable section

def one (c ω x : ℝ) := min (ω*x/2) (c-ω*x/2)
def two (c d ω x : ℝ) := min (ω*x) (min d (2*c-ω*x))
def gain (c d ω S : ℝ) :=
  (integrate 1 T (one c ω) +
   integrate a b (fun x => two c d ω x - one c ω x) - S*ω)/R

theorem one_cont (c ω : ℝ) : Continuous (one c ω) := by unfold one; fun_prop
theorem two_cont (c d ω : ℝ) : Continuous (two c d ω) := by unfold two; fun_prop

theorem zero_weight {c : ℝ} (hc : 0 ≤ c) (d S : ℝ) : gain c d 0 S = theta*min 0 d := by
  have he : one c 0 = fun _ => 0 := by
    funext x; simp [one,min_eq_left hc]
  have he' : two c d 0 = fun _ => min 0 d := by
    funext x
    simp only [two,zero_mul,sub_zero,←min_assoc]
    exact min_eq_left ((min_le_left _ _).trans (by linarith))
  rw [gain,he,he']
  simp only [sub_zero,mul_zero]
  rw [constant (by norm_num) (by norm_num [T]),constant (by norm_num [a]) (by norm_num [b]),
    ←fraction]
  ring

theorem first_order {s : ℝ} (hs : 0 ≤ s) (t : ℝ) :
    one s (t*s) = fun x => s/2*tent t x := by
  funext x
  unfold one tent
  rcases le_or_gt (t*x) (2-t*x) with h|h
  · rw [min_eq_left h,min_eq_left (by linarith only [mul_le_mul_of_nonneg_left h hs])]
    ring
  · rw [min_eq_right h.le,min_eq_right (by linarith only [mul_le_mul_of_nonneg_left h.le hs])]
    ring

theorem second_order {s d : ℝ} (hs : 4 ≤ s) (hd : s-1 ≤ d) (t x : ℝ) :
    s/2 * tent t x - defect t x ≤ two s d (t*s) x - one s (t*s) x := by
  rw [first_order (by linarith : 0 ≤ s)]
  have he : tent t x = 1 - |1-t*x| := by
    by_cases h : t*x ≤ 1
    · rw [tent,abs_of_nonneg (by linarith : 0 ≤ 1-t*x),min_eq_left (by linarith)]; ring
    · rw [tent,abs_of_nonpos (by linarith : 1-t*x ≤ 0),min_eq_right (by linarith)]; ring
  have hp : 0 ≤ defect t x := le_max_left _ _
  have hx : 1-4*|1-t*x| ≤ defect t x := le_max_right _ _
  have hh : 0 ≤ s := by linarith
  have hu : s*tent t x - defect t x ≤ two s d (t*s) x := by
    unfold two
    apply le_min
    · linarith only [hp,mul_le_mul_of_nonneg_left
        (show tent t x ≤ t*x from min_le_left _ _) hh]
    · apply le_min
      · rw [he]
        linarith only [hd,hx,mul_le_mul_of_nonneg_right hs (abs_nonneg (1-t*x))]
      · linarith only [hp,mul_le_mul_of_nonneg_left
          (show tent t x ≤ 2-t*x from min_le_right _ _) hh]
  linarith only [hu]

theorem lower_gain {s d t : ℝ} (hs : 4 ≤ s) (hd : s-1 ≤ d) (ht : 0 < t) (S : ℝ) :
    4*s*contribution t S ≤ gain s d (t*s) S := by
  have h₁ : 0 < a := by norm_num [a]
  have h₂ : 0 < b := by norm_num [b]
  have h₃ : (1:ℝ) ≤ T := by norm_num [T]
  have hi := monotone (f:=fun x => s/2*tent t x - defect t x)
    (g:=fun x => two s d (t*s) x - one s (t*s) x)
    h₁ ordered.2.1.le ((continuous_const.mul (tent_cont t)).sub (defect_cont t))
    ((two_cont _ _ _).sub (one_cont _ _)) (fun x _ _ => second_order hs hd t x)
  rw [difference (f:=fun x => s/2*tent t x) (g:=defect t) h₁ h₂
    (continuous_const.mul (tent_cont t)) (defect_cont t),multiple,correction_integral ht,
    J_integral ht h₁ ordered.2.1.le] at hi
  have hh : integrate 1 T (one s (t*s)) = s/2*J t 1 T := by
    rw [first_order (by linarith : 0 ≤ s),multiple,J_integral ht (by norm_num) h₃]
  rw [gain,hh,contribution,←mul_div_assoc]
  apply (div_le_div_iff₀ (by have := mass_pos; positivity) mass_pos).mpr
  linarith only [mul_le_mul_of_nonneg_right hi mass_pos.le,
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith only [hs] : 0 ≤ s/4-1) (show 0 ≤ correction t by
      rw [←correction_integral ht]
      have h := monotone (f:=fun _ => 0) h₁ ordered.2.1.le continuous_const (defect_cont t)
        (fun _ _ _ => le_max_left _ _)
      rwa [constant h₁ h₂,zero_mul] at h)) mass_pos.le]

end
end Rudin.Profile
