/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Integrals

@[expose] public section


namespace Rudin.Profile
open Real
noncomputable section

def tent (t x : ℝ) := min (t*x) (2-t*x)
def defect (t x : ℝ) := max 0 (1-4*|1-t*x|)

theorem tent_cont (t : ℝ) : Continuous (tent t) :=
  (continuous_const.mul continuous_id).min (continuous_const.sub (continuous_const.mul continuous_id))

theorem defect_cont (t : ℝ) : Continuous (defect t) := by
  unfold defect
  fun_prop

variable {l m u t : ℝ}

theorem clamp_right {x : ℝ} (h : l < clamp l u x) : clamp l u x ≤ x := by
  unfold clamp at *
  have hh := (lt_max_iff.mp h).resolve_left (lt_irrefl _)
  exact (max_eq_right hh.le).trans_le (min_le_right _ _)

theorem clamp_left {x : ℝ} (h : clamp l u x < u) : x ≤ clamp l u x := by
  unfold clamp at *
  have hh : x < u := by
    have := (le_max_right l (min u x)).trans_lt h
    exact (min_lt_iff.mp this).resolve_left (lt_irrefl _)
  rw [min_eq_right hh.le]
  exact le_max_right _ _

theorem clamp_mono (l u : ℝ) : Monotone (clamp l u) :=
  fun _ _ h => max_le_max le_rfl (min_le_min le_rfl h)

theorem on_segment {f g : ℝ → ℝ} (h : l ≤ u)
    (he : l < u → ∀ x, l ≤ x → x ≤ u → f x = g x) :
    integrate l u f = integrate l u g := by
  rcases h.eq_or_lt with heq|hl
  · subst u; simp [integrate]
  · exact integral_eq h (he hl)

theorem log_join (hl : 0 < l) (hm : 0 < m) (hu : 0 < u) :
    log (m/l) - log (u/m) = log (m*m/l/u) := by
  rw [log_div hm.ne' hl.ne',log_div hu.ne' hm.ne',log_div (by positivity) hu.ne',
    log_div (by positivity) hl.ne',log_mul hm.ne' hm.ne']
  ring

theorem J_integral (ht : 0 < t) (hl : 0 < l) (hu : l ≤ u) :
    integrate l u (tent t) = J t l u := by
  let v := clamp l u (1/t)
  have hv : l ≤ v := le_max_left _ _
  have hv' : v ≤ u := max_le hu (min_le_left _ _)
  have hp := hl.trans_le hv
  have hq := hl.trans_le hu
  have h₁ : integrate l v (tent t) = integrate l v (fun x => t*x) := by
    apply on_segment hv
    intro he x _ hx
    have hh := (le_div_iff₀ ht).mp (hx.trans (clamp_right he))
    exact min_eq_left (by linarith)
  have h₂ : integrate v u (tent t) = integrate v u (fun x => 2-t*x) := by
    apply on_segment hv'
    intro he x hx _
    have hh := (div_le_iff₀ ht).mp ((clamp_left he).trans hx)
    exact min_eq_right (by linarith)
  rw [split hl hp hq (tent_cont t),h₁,h₂,linear hl hp,
    difference (f:=fun _ => 2) (g:=fun x => t*x) hp hq continuous_const (continuous_const.mul continuous_id),
    constant hp hq,linear hp hq]
  change _ = t*log (v*v/l/u)+2*(1/v-1/u)
  rw [←log_join hl hp hq]
  ring

end
end Rudin.Profile
