/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.CrossRatio

@[expose] public section


/-! Any point in the fourth-root and cubic cover is disjoint from
the entire real projective line, in particular from the rational lines. -/
namespace Rudin.Distances.Cover
open Complex
open scoped ComplexConjugate
noncomputable section

def zeta : ℂ := ⟨-1/2,Real.sqrt 3/2⟩
def X (w : ℂ) := 1-w
def Y (w : ℂ) := zeta-zeta^2*w

theorem cube : zeta^2 + zeta + 1 = 0 := by
  apply Complex.ext <;> simp [zeta,sq] <;> nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]

theorem zeta_conj : conj zeta = zeta^2 := by
  rw [show zeta^2 = -1-zeta by linear_combination cube]
  apply Complex.ext <;> simp [zeta] ; ring

theorem zeta_ne : zeta ≠ zeta^2 := by
  rw [←zeta_conj]
  intro he
  have hh := congrArg Complex.im he
  simp [zeta] at hh
  have hp := Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 3)
  linarith

theorem unit_of_real {w : ℂ} {a b : ℝ} (hn : a ≠ 0 ∨ b ≠ 0)
    (h : (a:ℂ)*Y w = b*X w) : ‖w‖ = 1 := by
  let d := (a:ℂ)*zeta^2-b
  have hc : conj d = (a:ℂ)*zeta-b := by
    unfold d
    rw [←zeta_conj,map_sub,map_mul,conj_conj,conj_ofReal,conj_ofReal]
  have hw : w*d = conj d := by
    rw [hc]
    unfold d
    unfold X Y at h
    linear_combination -h
  have hd : d ≠ 0 := by
    intro he
    have hh := hc
    rw [he,map_zero] at hh
    have ha : (a:ℂ)*(zeta-zeta^2) = 0 := by
      unfold d at he
      linear_combination -hh - he
    have ha' : a = 0 := ofReal_eq_zero.mp
      ((mul_eq_zero.mp ha).resolve_right (sub_ne_zero.mpr zeta_ne))
    rw [ha'] at hh
    simp at hh
    exact hn.elim (fun h => h ha') (fun h => h hh)
  have he := congrArg (fun z : ℂ => ‖z‖) hw
  simp only [norm_mul,norm_conj] at he
  exact mul_right_cancel₀ (norm_ne_zero_iff.mpr hd) (he.trans (one_mul _).symm)

theorem real_fourth {w t : ℂ} (h : w^3*(1-t) = I*(1+t)) (hw : ‖w‖ = 1) :
    (t^4).im = 0 := by
  have hh := congrArg (fun z : ℂ => ‖z‖^2) h
  simp only [norm_mul,norm_pow,hw,one_pow,norm_I,one_mul,Complex.sq_norm] at hh
  have ht : t.re = 0 := by
    simp [normSq_apply] at hh
    linarith
  rw [show t^4=(t*t)*(t*t) by ring]
  simp [ht]

theorem off_real {s : Shape} {q A : ℕ} {z : Fin 4 → ℂ} {i j k : Fin 3} {w t : ℂ}
    (h : Slopes s i q A z) (hv : Valid s q A) (hq : s.span^2 < q) (hne : j ≠ k)
    (ht : t^4 = -(term z j / term z k)) (hw : w^3*(1-t) = I*(1+t))
    {a b : ℝ} (hn : a ≠ 0 ∨ b ≠ 0) : (a:ℂ)*Y w ≠ b*X w := by
  intro he
  have hh := real_fourth hw (unit_of_real hn he)
  rw [ht,neg_im,neg_eq_zero] at hh
  exact h.nonreal hv hq hne hh

end
end Rudin.Distances.Cover
