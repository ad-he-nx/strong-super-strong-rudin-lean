/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Rudin.Five
public import Rudin.Restricted

@[expose] public section


/-! The final real inequalities in §2. The hypotheses keep separate the
two sign averages, the local spectral comparison and the geometric bounds.
The stronger 256/27 factor in §2.6 is retained. -/
namespace Rudin
open Real

noncomputable def theta : ℝ := (1/1.555 - 1/3.408) / (1 - 1/4.666 + 1/1.555 - 1/3.408)

theorem theta_value : theta = 108076225 / 350923063 := by norm_num [theta]

/-- Variables are real logarithms or the averages in §2.2. The spectral
comparison field includes the costs at 2 and 3 and the bound Φ ≤ -0.306. -/
structure Averages where
  X : ℝ
  M : ℝ
  height : ℝ
  K : ℝ
  Us : ℝ
  Ug : ℝ
  Vs : ℝ
  Vg : ℝ

structure Estimates (Q D : ℝ) (x : Averages) : Prop where
  root : Q < 2*x.X
  center : 2*x.K ≤ x.Us
  vs : 0 ≤ x.Vs
  mass : (x.X-x.K)/2 - x.Ug/4 ≤ x.M
  arch : x.height-x.M ≤ 3/2*log 2 + D + 2*x.K - x.Vg/6
  spectral : 0.10237*x.M ≤ x.height/12 + 5/6*log 2 + 1/4*log 3 - 0.306 +
    (theta/2)*x.Ug + (0.10237/6+11*theta/36)*x.Vg + 5*theta*log 2 + 2*theta*log 3
  smallPrimes : 5*log 2 + 2*log 3 ≤ x.Us+x.Vs
  vandermonde : x.Us+x.Ug+x.Vs+x.Vg ≤ 10*D + 5/2*log 5 - 16*log 2
  split : x.Us+x.Ug ≤ 4*D - (8*log 2 - 3*log 3)

set_option maxHeartbeats 800000 in
theorem height_arithmetic {Q D : ℝ} {x : Averages} (hd : 0 ≤ D) (h : Estimates Q D x) :
    Q < 273.575 * D + 241.89 := by
  obtain ⟨hr,hc,hv,hm,ha,hs,hp,hw,hu⟩ := h
  rw [theta_value] at hs
  have H : (0.10237-1/12)/4*Q <
      (theta/2+(0.10237-1/12)/4)*x.Ug +
      (11*theta/36+(0.10237-1/12)/6)*x.Vg +
      (1/6+(0.10237-1/12)/2)*x.K + (3/2*log 2+D)/12 +
      5*theta*log 2 + 2*theta*log 3 + 5/6*log 2 + 1/4*log 3 - 0.306 := by
    rw [theta_value]
    linarith only [hr,hm,ha,hs]
  rw [theta_value] at H
  linarith only [H,hc,hv,hp,hw,hu,hd,log_two_gt_d9,log_two_lt_d9,
    log_three_gt_d9,log_three_lt_d9,log_five_lt_d9]

/-- Remaining geometric and arithmetic input for five closely spaced hits.
This is a proposition to be proved. It is never registered as an axiom. -/
def FiveInput : Prop :=
  ∀ (n : ℕ) (q a : ℤ) (v : ℕ → ℕ), Chain n q a v → 0 < q → 0 < a → IsCoprime a q →
    ∀ D i : ℕ, D^2 < q.natAbs → Cluster n D v i →
      ∃ x, Estimates (log (q.natAbs:ℝ)) (log (D:ℝ)) x

theorem Rival.height {n : ℕ} {q a : ℤ} {v : ℕ → ℕ}
    (r : Rival n q a v) (hn : 144 ≤ n) (h : FiveInput) :
    log (q.natAbs:ℝ) < 273.575 * log (width (n+1):ℝ) + 241.89 := by
  obtain ⟨hD,i,hi⟩ := r.five hn
  obtain ⟨x,hx⟩ := h _ _ _ _ r.toChain (by have := r.step; omega)
    r.positive r.primitive _ _ hD hi
  have hw : 1 ≤ width (n+1) := by unfold width; split <;> omega
  exact height_arithmetic (log_nonneg (by exact_mod_cast hw)) hx

/-- Converts the height estimate to an integer polynomial bound. -/
theorem Rival.polynomial {n : ℕ} {q a : ℤ} {v : ℕ → ℕ}
    (r : Rival n q a v) (hn : 144 ≤ n) (h : FiveInput) :
    q.natAbs ≤ 3^495 * (n+1)^274 := by
  have hq : 0 < q := by have := r.step; omega
  have hp := Int.natAbs_pos.mpr hq.ne'
  have hw : 1 ≤ width (n+1) := by unfold width; split <;> omega
  have hw' : 0 < (width (n+1):ℝ) := by exact_mod_cast hw
  have hm : 0 < ((n+1:ℕ):ℝ) := by positivity
  have hd : (width (n+1):ℝ) ≤ 3*((n+1:ℕ):ℝ) := by exact_mod_cast width_le (by omega : 145 ≤ n+1)
  have he := log_le_log hw' hd
  rw [log_mul (by norm_num) hm.ne'] at he
  have hl := log_nonneg (show (1:ℝ) ≤ width (n+1) by exact_mod_cast hw)
  have hu : (q.natAbs:ℝ) ≤ 3^495 * ((n+1:ℕ):ℝ)^274 := by
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_mul (by positivity) (by positivity),log_pow,log_pow]
    push_cast at he ⊢
    linarith only [r.height hn h,he,hl,log_three_gt_d9]
  exact_mod_cast hu

/-- A fixed global hit cutoff. The construction
retains a symbolic bound to avoid evaluating a doubly exponential numeral. -/
theorem finite_of_five (h : FiveInput) : ∃ T : ℕ, ∀ n : ℕ, T ≤ n → Excluded n := by
  obtain ⟨C,B,hp⟩ : ∃ C B : ℕ, ∀ (n : ℕ) (q a : ℤ) (v : ℕ → ℕ),
      Rival n q a v → 144 ≤ n → q.natAbs ≤ C * (n+1)^B :=
    ⟨3^495,274,fun _ _ _ _ r hn => r.polynomial hn h⟩
  refine ⟨factor (B+1)*C + 144, ?_⟩
  intro n hn q a v r
  have hl : 144 ≤ n := by omega
  have := r.bounded_hits hl C B (hp _ _ _ _ r hl)
  omega

end Rudin
