/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Allocation
public import Rudin.TightTest

@[expose] public section


/-! Explicit statement of the remaining spectral input, before any
averaging estimates. All terms are fixed by the five integer positions,
the step, the starting square and the choice of center. -/
namespace Rudin.Profile
open Real Distances Distances.Local
noncomputable section

def schedule {s : Shape} {q A : ℕ} (h : Valid s q A) (i : Fin 3) : Gains :=
  fun p e => if hp : p.Prime then
    allocation (ord p (s.U i)) ((localSlopes (hp:=⟨hp⟩) p i h).edge e)
  else fun _ => 0

def lowerSum {s : Shape} {q A : ℕ} (h : Valid s q A) (i : Fin 3) :=
  totalGain s i q A (schedule h i) + idle (-5)*log 2 + idle (-2)*log 3

def Comparison : Prop :=
  ∀ (s : Shape) (q A : ℕ) (h : Valid s q A), s.span^2 < q →
    ∀ i, s.Balanced q A i →
      lowerSum h i ≤ Local.height h i/12 + 5/6*log 2 + 1/4*log 3 + Phi

theorem schedule_ok {s : Shape} {q A : ℕ} (h : Valid s q A) (i : Fin 3) :
    GoodGains h i (schedule h i) := by
  intro p hp _ _ e
  rw [schedule,dite_eq_left hp]
  exact admissible _ _

theorem deficit_bound {s : Shape} {q A : ℕ} (h : Valid s q A) (i : Fin 3) :
    0.10237 * Local.bigMass h i - lowerSum h i ≤
      theta/2*(Local.data h i).Ug + (0.10237/6+11*theta/36)*(Local.data h i).Vg +
      5*theta*log 2 + 2*theta*log 3 := by
  have hh := sum_good h i (schedule_ok h i)
  unfold rate at hh
  have he : (Local.data h i).M = Local.bigMass h i := rfl
  rw [he] at hh
  rw [lowerSum,idle_eq,idle_eq,min_eq_right (by norm_num : (-5:ℝ) ≤ 0),
    min_eq_right (by norm_num : (-2:ℝ) ≤ 0)]
  linarith only [hh]

theorem Comparison.spectral (hc : Comparison) : SpectralInput := by
  intro s q A h hq i hi
  unfold Spectral
  rw [show (Local.data h i).M = Local.bigMass h i from rfl,
    show (Local.data h i).height = Local.height h i from rfl]
  linarith only [deficit_bound h i,hc s q A h hq i hi,phi_bound]

theorem Comparison.large (hc : Comparison) :
    ∀ n : ℕ, 313 ≤ n → Excluded n := fun _ => hc.spectral.large

theorem Comparison.equivalence (hc : Comparison) :
    Test.tightTest = true ↔ Strong ∧ SuperStrong :=
  Test.tight_iff hc.spectral

theorem Comparison.finish (hc : Comparison) (hs : SmallInput) (ht : Certificates) :
    Strong ∧ SuperStrong ∧ AllScales := hc.spectral.combine hs ht

end
end Rudin.Profile
