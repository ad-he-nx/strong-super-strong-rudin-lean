/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Geometry
public import Rudin.Window

@[expose] public section


/-! A sharper version of the height calculation, including the case
where the first index need not exceed the span. Logarithms are natural. -/
namespace Rudin.Distances
open Real

structure Core (D E : ℝ) (x : Averages) : Prop where
  mass : (x.X-x.K)/2 - x.Ug/4 ≤ x.M
  arch : x.height-x.M ≤ 3/2*log 2 + D + E + 2*x.K - x.Vg/6
  spectral : 0.10237*x.M ≤ x.height/12 + 5/6*log 2 + 1/4*log 3 - 0.306 +
    (theta/2)*x.Ug + (0.10237/6+11*theta/36)*x.Vg + 5*theta*log 2 + 2*theta*log 3

structure Geometric (Q D : ℝ) (x : Averages) : Prop where
  root : Q < 2*x.X
  center : 2*x.K ≤ x.Us
  vs : 0 ≤ x.Vs
  smallPrimes : 5*log 2 + 2*log 3 ≤ x.Us+x.Vs
  vandermonde : x.Us+x.Ug+x.Vs+x.Vg ≤ 10*D + (3*log 3-7*log 7-8*log 2)/2
  split : x.Us+x.Ug ≤ 4*D - (8*log 2 - 3*log 3)

theorem geometry {s : Shape} {q A D : ℕ} (h : Valid s q A) (hd : s.span ≤ D)
    {i : Fin 3} (hb : s.Balanced q A i) (M H : ℝ) :
    Geometric (log (q:ℝ)) (log (D:ℝ)) (s.data i q A M H) := by
  constructor
  · simp only [Shape.data]
    linarith only [s.root_log i h.step h.positive]
  · simp only [Shape.data]
    linarith only [small_mono hb.1 hb.2]
  · exact small_nonneg _
  · exact s.low i
  · simp only [Shape.data]
    linarith only [s.high i hd]
  · simp only [Shape.data]
    linarith only [s.central i hd]

theorem legacy {Q D : ℝ} {x : Averages} (h : Geometric Q D x) (hi : Core D 0 x) :
    Estimates Q D x := by
  refine ⟨h.root,h.center,h.vs,hi.mass,by simpa only [add_zero] using hi.arch,
    hi.spectral,h.smallPrimes,?_,h.split⟩
  linarith only [h.vandermonde,seven_floor,log_three_lt_d9,log_two_lt_d9,log_five_gt_d9]

set_option maxHeartbeats 800000 in
theorem refined_height {Q D E : ℝ} {x : Averages} (hd : 0 ≤ D) (he : 0 ≤ E)
    (h : Geometric Q D x) (hi : Core D E x) :
    Q < 273.575 * D + 224.14 + 17.511*E := by
  obtain ⟨hr,hc,hv,hp,hw,hu⟩ := h
  obtain ⟨hm,ha,hs⟩ := hi
  rw [theta_value] at hs
  have H : (0.10237-1/12)/4*Q <
      (theta/2+(0.10237-1/12)/4)*x.Ug +
      (11*theta/36+(0.10237-1/12)/6)*x.Vg +
      (1/6+(0.10237-1/12)/2)*x.K + (3/2*log 2+D+E)/12 +
      5*theta*log 2 + 2*theta*log 3 + 5/6*log 2 + 1/4*log 3 - 0.306 := by
    rw [theta_value]
    linarith only [hr,hm,ha,hs]
  rw [theta_value] at H
  linarith only [H,hc,hv,hp,hw,hu,hd,he,log_two_gt_d9,log_two_lt_d9,
    log_three_gt_d9,log_three_lt_d9,seven_floor]

noncomputable def extra (s : Shape) (q A D : ℕ) : ℝ :=
  if q*s.span < A then 0 else log 2 + log (D:ℝ)/2

/-- Only the sign and height estimates are left in this hypothesis.
The measured configuration must consist of five actual squares. -/
def HeightInput : Prop :=
  ∀ (s : Shape) (q A : ℕ), Valid s q A → s.span^2 < q →
    ∀ i, s.Balanced q A i → ∃ M H : ℝ,
      Core (log (s.span:ℝ)) (extra s q A s.span) (s.data i q A M H)

theorem HeightInput.five (h : HeightInput) : FiveInput := by
  intro n q a v c hq ha hc D i hD hi
  obtain ⟨s,A,hv,hd,h₀⟩ := close_window c hq ha hc hi
  obtain ⟨j,hb⟩ := s.balanced hv.positive hv.primitive
  obtain ⟨M,H,hi'⟩ := h s _ _ hv ((Nat.pow_le_pow_left hd 2).trans_lt hD) _ hb
  rw [extra,ite_eq_left h₀] at hi'
  refine ⟨_,legacy (geometry hv hd hb M H) ⟨hi'.mass,?_,hi'.spectral⟩⟩
  have hp := s.pos
  have hw := log_le_log (by positivity : 0 < (s.span:ℝ)) (by exact_mod_cast hd : (s.span:ℝ) ≤ D)
  exact hi'.arch.trans (by gcongr)

theorem HeightInput.bound (h : HeightInput) {s : Shape} {q A : ℕ}
    (hv : Valid s q A) (hq : s.span^2 < q) :
    log (q:ℝ) < 273.575 * log (s.span:ℝ) + 224.14 + 17.511*extra s q A s.span := by
  obtain ⟨j,hb⟩ := s.balanced hv.positive hv.primitive
  obtain ⟨M,H,hi⟩ := h s _ _ hv hq _ hb
  have hp := s.pos
  have hl := log_nonneg (by exact_mod_cast (show 1 ≤ s.span from hp) : (1:ℝ) ≤ s.span)
  refine refined_height hl ?_ (geometry hv le_rfl hb M H) hi
  unfold extra
  split <;> positivity

end Rudin.Distances
