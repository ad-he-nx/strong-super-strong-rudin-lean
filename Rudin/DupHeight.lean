/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.DupBounds

@[expose] public section


/-! Limit of the normalized duplication heights, on the entire
outer interval, with infinity allowed. The numerator dominates
the denominator and the normalized heights decrease. -/
namespace Rudin.Elliptic.Split.Coord
open Filter Real
open scoped Topology
variable {E : Split} (z : E.Coord)

def step : ℕ → E.Coord
  | 0 => z
  | n+1 => (step n).double

theorem step_next (n : ℕ) : z.step (n+1) = (z.step n).double := by rw [step]

theorem step_first (n : ℕ) : z.step (n+1) = z.double.step n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [step_next,ih,step_next]

noncomputable section

def level (n : ℕ) := (z.step n).h / 4^n

theorem antitone : Antitone z.level := by
  apply antitone_nat_of_succ_le
  intro n
  unfold level
  rw [step_next,pow_succ,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right (z.step n).h_double.2 (by positivity : 0 ≤ (4:ℝ)^n)]

theorem bounded : BddBelow (Set.range z.level) := by
  refine ⟨0,?_⟩
  rintro _ ⟨n,rfl⟩
  exact div_nonneg (z.step n).h_nonneg (by positivity)

theorem telescoping (n : ℕ) :
    4^n*(z.h-E.error)+E.error ≤ (z.step n).h := by
  induction n with
  | zero => simp [step]
  | succ n ih =>
    rw [step_next,pow_succ]
    linarith only [ih,(z.step n).h_double.1]

def canonical := ⨅ n, z.level n

theorem limit : Tendsto z.level atTop (𝓝 z.canonical) :=
  tendsto_atTop_ciInf z.antitone z.bounded

theorem canonical_nonneg : 0 ≤ z.canonical :=
  le_ciInf (fun n => div_nonneg (z.step n).h_nonneg (by positivity))

theorem estimate : z.h-E.error ≤ z.canonical ∧ z.canonical ≤ z.h := by
  constructor
  · apply le_ciInf
    intro n
    unfold level
    rw [le_div_iff₀ (by positivity)]
    linarith only [z.telescoping n,E.error_nonneg]
  · have hh := ciInf_le z.bounded 0
    apply hh.trans
    simp [level,step]

theorem canonical_double : z.double.canonical = 4*z.canonical := by
  have ht := (z.limit.comp (tendsto_add_atTop_nat 1)).const_mul 4
  apply tendsto_nhds_unique z.double.limit
  have he : z.double.level = fun n => 4 * z.level (n+1) := by
    funext n
    unfold level
    rw [step_first,pow_succ]
    ring
  rw [he]
  exact ht

theorem canonical_step (n : ℕ) : (z.step n).canonical = 4^n*z.canonical := by
  induction n with
  | zero => simp [step]
  | succ n ih => rw [step_next,canonical_double,ih,pow_succ]; ring

theorem certificate (n : ℕ) :
    (z.step n).h-E.error ≤ 4^n*z.canonical ∧ 4^n*z.canonical ≤ (z.step n).h := by
  rw [← z.canonical_step]
  exact (z.step n).estimate

end
end Rudin.Elliptic.Split.Coord
