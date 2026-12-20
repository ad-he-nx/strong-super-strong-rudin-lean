/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Axes

@[expose] public section


/-! The three Plücker products and the determinant of their real and
imaginary parts. The three cases correspond to the three possible
centers of five increasing hits. -/
namespace Rudin.Distances
open Complex
noncomputable section

def term (z : Fin 4 → ℂ) : Fin 3 → ℂ :=
  ![(z 0-z 2)*(z 1-z 3), (z 0-z 1)*(z 2-z 3), (z 0-z 3)*(z 1-z 2)]

def det (x y : ℂ) : ℝ := x.im*y.re-x.re*y.im

theorem plucker (z : Fin 4 → ℂ) : term z 0 = term z 1 + term z 2 := by
  simp [term]
  ring

variable {s : Shape} {q A : ℕ} {z : Fin 4 → ℂ} {i : Fin 3}

theorem Slopes.first_det (h : Slopes s 0 q A z) (ha : 0 < A) :
    det (term z 0) (term z 1) ≠ 0 := by
  have he : det (term z 0) (term z 1) =
      -(z 0).im*((z 1).re-(z 2).re)*((z 1).re-(z 3).re)*((z 2).re-(z 3).re) := by
    simp [det,term,h.imag 0 (by decide),h.real 1 (by decide),h.real 2 (by decide),
      h.real 3 (by decide)]
    ring
  have hz : (z 0).im ≠ 0 := fun hh => h.ne_zero ha 0 (Complex.ext (h.imag 0 (by decide)) hh)
  rw [he]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hz)
    (sub_ne_zero.mpr (h.real_ne ha (by decide) (by decide) (by decide))))
    (sub_ne_zero.mpr (h.real_ne ha (by decide) (by decide) (by decide))))
    (sub_ne_zero.mpr (h.real_ne ha (by decide) (by decide) (by decide)))

theorem Slopes.last_det (h : Slopes s 2 q A z) (ha : 0 < A) :
    det (term z 0) (term z 1) ≠ 0 := by
  have he : det (term z 0) (term z 1) =
      -(z 3).re*((z 0).im-(z 1).im)*((z 0).im-(z 2).im)*((z 1).im-(z 2).im) := by
    simp [det,term,h.imag 0 (by decide),h.imag 1 (by decide),h.imag 2 (by decide),
      h.real 3 (by decide)]
    ring
  have hz : (z 3).re ≠ 0 := fun hh => h.ne_zero ha 3 (Complex.ext hh (h.real 3 (by decide)))
  rw [he]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hz)
    (sub_ne_zero.mpr (h.imag_ne ha (by decide) (by decide) (by decide))))
    (sub_ne_zero.mpr (h.imag_ne ha (by decide) (by decide) (by decide))))
    (sub_ne_zero.mpr (h.imag_ne ha (by decide) (by decide) (by decide)))

theorem Slopes.middle_det (h : Slopes s 1 q A z) (hv : Valid s q A) (hq : s.span^2 < q) :
    det (term z 0) (term z 1) ≠ 0 := by
  have he : det (term z 0) (term z 1) =
      ((z 0).im-(z 1).im)*((z 2).re-(z 3).re)*((z 0).im*(z 1).im-(z 2).re*(z 3).re) := by
    simp [det,term,h.imag 0 (by decide),h.imag 1 (by decide),h.real 2 (by decide),
      h.real 3 (by decide)]
    ring
  rw [he]
  exact mul_ne_zero (mul_ne_zero
    (sub_ne_zero.mpr (h.imag_ne hv.positive (by decide) (by decide) (by decide)))
    (sub_ne_zero.mpr (h.real_ne hv.positive (by decide) (by decide) (by decide))))
    (sub_ne_zero.mpr (h.products hv hq))

theorem Slopes.main_det (h : Slopes s i q A z) (hv : Valid s q A) (hq : s.span^2 < q) :
    det (term z 0) (term z 1) ≠ 0 := by
  fin_cases i
  · exact h.first_det hv.positive
  · exact h.middle_det hv hq
  · exact h.last_det hv.positive

theorem Slopes.term_ne (h : Slopes s i q A z) (ha : 0 < A) (j : Fin 3) : term z j ≠ 0 := by
  have hh {a b : Fin 4} (he : a ≠ b) : z a-z b ≠ 0 :=
    sub_ne_zero.mpr ((h.injective ha).ne he)
  fin_cases j <;> simp only [term,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Fin.reduceFinMk] <;> exact mul_ne_zero (hh (by decide)) (hh (by decide))

theorem det_swap (x y : ℂ) : det x y = -det y x := by unfold det; ring

theorem Slopes.term_det (h : Slopes s i q A z) (hv : Valid s q A) (hq : s.span^2 < q)
    {j k : Fin 3} (hne : j ≠ k) : det (term z j) (term z k) ≠ 0 := by
  have hd := h.main_det hv hq
  have h₂ : term z 2 = term z 0 - term z 1 := eq_sub_of_add_eq' (plucker z).symm
  have h₀₂ : det (term z 0) (term z 2) = -det (term z 0) (term z 1) := by
    rw [h₂]
    simp [det]
    ring
  have h₁₂ : det (term z 1) (term z 2) = -det (term z 0) (term z 1) := by
    rw [h₂]
    simp [det]
    ring
  have hu : det (term z 0) (term z 2) ≠ 0 := h₀₂ ▸ neg_ne_zero.mpr hd
  have hw : det (term z 1) (term z 2) ≠ 0 := h₁₂ ▸ neg_ne_zero.mpr hd
  fin_cases j <;> fin_cases k <;> first | exact absurd rfl hne | exact hd | exact hu | exact hw |
    (rwa [det_swap,neg_ne_zero])

theorem Slopes.nonreal (h : Slopes s i q A z) (hv : Valid s q A) (hq : s.span^2 < q)
    {j k : Fin 3} (hne : j ≠ k) : (term z j / term z k).im ≠ 0 := by
  rw [Complex.div_im,←sub_div]
  exact div_ne_zero (h.term_det hv hq hne) (normSq_pos.mpr (h.term_ne hv.positive k)).ne'

end
end Rudin.Distances
