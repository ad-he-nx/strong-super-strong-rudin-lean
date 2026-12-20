/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Heights
public import Rudin.BoundedTest
public import Rudin.Assembly

@[expose] public section


/-! The spectral comparison is the remaining hypothesis in this
height argument. Both sign inequalities use the same explicitly
defined averages as the spectral statement. -/
namespace Rudin.Distances
open Real

def Spectral (x : Averages) : Prop :=
  0.10237*x.M ≤ x.height/12 + 5/6*log 2 + 1/4*log 3 - 0.306 +
    (theta/2)*x.Ug + (0.10237/6+11*theta/36)*x.Vg + 5*theta*log 2 + 2*theta*log 3

def SpectralInput : Prop :=
  ∀ (s : Shape) (q A : ℕ) (hv : Valid s q A), s.span^2 < q →
    ∀ i, s.Balanced q A i → Spectral (Local.data hv i)

variable {s : Shape} {q A : ℕ} {i : Fin 3}

theorem core (hv : Valid s q A) (hs : Spectral (Local.data hv i)) :
    Core (log (s.span:ℝ)) (Arch.penalty s q A) (Local.data hv i) :=
  ⟨Local.mass hv i,Local.arch hv i,hs⟩

theorem SpectralInput.height (h : SpectralInput) : HeightInput := by
  intro s q A hv hq i hb
  have hc := core hv (h s q A hv hq i hb)
  refine ⟨Local.bigMass hv i,Local.height hv i,hc.mass,?_,hc.spectral⟩
  apply hc.arch.trans
  change _ ≤ 3/2*log 2 + log (s.span:ℝ) + extra s q A s.span +
      2*(Local.data hv i).K - (Local.data hv i).Vg/6
  linarith only [Arch.penalty_le s q A]

theorem SpectralInput.refined (h : SpectralInput) (hv : Valid s q A) (hq : s.span^2 < q) :
    log (q:ℝ) < 273.575 * log (s.span:ℝ) + 224.14 + 17.511*Arch.penalty s q A := by
  obtain ⟨j,hb⟩ := s.balanced hv.positive hv.primitive
  have hc := core hv (h s q A hv hq j hb)
  exact refined_height (log_nonneg (Arch.one_le s)) (Arch.penalty_nonneg s q A)
    (geometry hv le_rfl hb (Local.bigMass hv j) (Local.height hv j)) hc

theorem SpectralInput.general (h : SpectralInput) (hv : Valid s q A) :
    log (q:ℝ) < 282.331 * log (s.span:ℝ) + 224.14 := by
  have hl : 0 ≤ log (s.span:ℝ) := log_nonneg (Arch.one_le s)
  rcases le_or_gt q (s.span^2) with he|he
  · have hh := log_le_log (by exact_mod_cast hv.step : 0 < (q:ℝ))
      (by exact_mod_cast he : (q:ℝ) ≤ (s.span:ℝ)^2)
    rw [log_pow] at hh
    push_cast at hh
    linarith only [hh,hl]
  have hh := h.refined hv he
  unfold Arch.penalty Arch.D at hh
  split at hh <;> linarith only [hh,hl]

theorem SpectralInput.large (h : SpectralInput) {n : ℕ} (hn : 313 ≤ n) : Excluded n :=
  large_exclude h.height.five _ hn

theorem SpectralInput.finite (h : SpectralInput) :
    Test.completeTest = true ↔ Strong ∧ SuperStrong :=
  Test.effective_iff h.height

theorem SpectralInput.combine (h : SpectralInput) (h₀ : SmallInput) (tables : Certificates) :
    Strong ∧ SuperStrong ∧ AllScales :=
  ⟨strong_of_inputs h₀.later h.height.five tables,
    UP0727_of_inputs h₀ h.height.five tables,allScales_of_inputs h₀ h.height.five tables⟩

end Rudin.Distances
