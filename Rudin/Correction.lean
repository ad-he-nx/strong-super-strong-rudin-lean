/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Tents

@[expose] public section


namespace Rudin.Profile
open Real
noncomputable section

theorem correction_integral {t : ℝ} (ht : 0 < t) :
    integrate a b (defect t) = correction t := by
  let l := clamp a b (3/4/t)
  let v := clamp a b (1/t)
  let u := clamp a b (5/4/t)
  have hal : a ≤ l := le_max_left _ _
  have hlv : l ≤ v := clamp_mono _ _ (div_le_div_of_nonneg_right (by norm_num) ht.le)
  have hvu : v ≤ u := clamp_mono _ _ (div_le_div_of_nonneg_right (by norm_num) ht.le)
  have hub : u ≤ b := max_le ordered.2.1.le (min_le_left _ _)
  have ha : 0 < a := by norm_num [a]
  have hl := ha.trans_le hal
  have hv := hl.trans_le hlv
  have hu := hv.trans_le hvu
  have hb := hu.trans_le hub
  have h₀ : integrate a l (defect t) = integrate a l (fun _ => 0) := by
    apply on_segment hal
    intro he x _ hx
    have hh := (le_div_iff₀ ht).mp (hx.trans (clamp_right he))
    rw [defect,abs_of_nonneg (by linarith : 0 ≤ 1-t*x)]
    exact max_eq_left (by linarith)
  have h₁ : integrate l v (defect t) = integrate l v (fun x => 4*t*x-3) := by
    apply on_segment hlv
    intro he x hx hy
    have h₁ := (div_le_iff₀ ht).mp ((clamp_left (he.trans_le (hvu.trans hub))).trans hx)
    have h₂ := (le_div_iff₀ ht).mp (hy.trans (clamp_right (hal.trans_lt he)))
    rw [defect,abs_of_nonneg (by linarith : 0 ≤ 1-t*x),max_eq_right (by linarith)]
    ring
  have h₂ : integrate v u (defect t) = integrate v u (fun x => 5-4*t*x) := by
    apply on_segment hvu
    intro he x hx hy
    have h₁ := (div_le_iff₀ ht).mp ((clamp_left (he.trans_le hub)).trans hx)
    have h₂ := (le_div_iff₀ ht).mp (hy.trans (clamp_right ((hal.trans hlv).trans_lt he)))
    rw [defect,abs_of_nonpos (by linarith : 1-t*x ≤ 0),max_eq_right (by linarith)]
    ring
  have h₃ : integrate u b (defect t) = integrate u b (fun _ => 0) := by
    apply on_segment hub
    intro he x hx _
    have hh := (div_le_iff₀ ht).mp ((clamp_left he).trans hx)
    rw [defect,abs_of_nonpos (by linarith : 1-t*x ≤ 0)]
    exact max_eq_left (by linarith)
  rw [split ha hl hb (defect_cont t),split hl hv hb (defect_cont t),
    split hv hu hb (defect_cont t),h₀,h₁,h₂,h₃,
    difference (f:=fun x => 4*t*x) (g:=fun _ => 3) hl hv (by fun_prop) continuous_const,
    difference (f:=fun _ => 5) (g:=fun x => 4*t*x) hv hu continuous_const (by fun_prop),
    constant ha hl,constant hl hv,constant hv hu,constant hu hb,linear hl hv,linear hv hu]
  change _ = (-3)*(1/l-1/v)+5*(1/v-1/u)+4*t*log (v*v/l/u)
  rw [←log_join hl hv hu]
  ring

end
end Rudin.Profile
