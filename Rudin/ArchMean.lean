/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.ArchPair

@[expose] public section


/-! The exact mean over 16 signs and three pairings. Each of the six
distances not incident with the center contributes once. -/
namespace Rudin.Distances.Arch
open Real
noncomputable section
variable {s : Shape} {q A : ℕ} {z : Fin 4 → ℂ} {i : Fin 3}

theorem logV (s : Shape) (i : Fin 3) :
    log (s.V i:ℝ) = log (s.separation i 0 1:ℝ) + log (s.separation i 0 2:ℝ) +
    log (s.separation i 0 3:ℝ) + log (s.separation i 1 2:ℝ) +
    log (s.separation i 1 3:ℝ) + log (s.separation i 2 3:ℝ) := by
  have := sep_pos s i (by decide : (0:Fin 4) < 1)
  have := sep_pos s i (by decide : (0:Fin 4) < 2)
  have := sep_pos s i (by decide : (0:Fin 4) < 3)
  have := sep_pos s i (by decide : (1:Fin 4) < 2)
  have := sep_pos s i (by decide : (1:Fin 4) < 3)
  have := sep_pos s i (by decide : (2:Fin 4) < 3)
  rw [←s.sep_product i]
  push_cast
  repeat rw [log_mul (by positivity) (by positivity)]

def measured (s : Shape) (i : Fin 3) (z : Fin 4 → ℂ) (e : Choice) (t : Fin 3) :=
  log (cost s i (signed z e) t)

theorem measured_mean (hv : Valid s q A) (h : Slopes s i q A z) :
    avg (measured s i z) = 2*log (C s i q A) + log (s.V i:ℝ)/3 := by
  have he {j k l m : Fin 4} (hj : j < k) (hl : l < m) (t : Fin 3)
      (ht : ∀ w, cost s i w t = pair s i w j k * pair s i w l m) :
      mean (fun e => measured s i z e t) =
        (log (C s i q A) + log (s.separation i j k:ℝ)) +
        (log (C s i q A) + log (s.separation i l m:ℝ)) := by
    rw [←pairMean hv h hj,←pairMean hv h hl,←mean_add]
    apply mean_congr
    intro e
    have hh : Slopes s i q A (signed z e) := h.signed e
    rw [measured,ht,log_mul (pair_pos hh hv.positive hj.ne).ne'
      (pair_pos hh hv.positive hl.ne).ne']
  unfold avg
  rw [he (by decide : (0:Fin 4) < 2) (by decide : (1:Fin 4) < 3) 0 (cost_zero s i),
    he (by decide : (0:Fin 4) < 1) (by decide : (2:Fin 4) < 3) 1 (cost_one s i),
    he (by decide : (0:Fin 4) < 3) (by decide : (1:Fin 4) < 2) 2 (cost_two s i),
    logV]
  ring

def ratio (z : Fin 4 → ℂ) (t k : Fin 3) := log (‖term z t‖ / ‖term z k‖)

theorem log_ratio (hv : Valid s q A) (h : Slopes s i q A z) (t k : Fin 3) :
    ratio z t k = log (cost s i z t)/2 - log (cost s i z k)/2 := by
  have hp := (s.pos_UV i).1
  have ht := norm_pos_iff.mpr (h.term_ne hv.positive t)
  have hk := norm_pos_iff.mpr (h.term_ne hv.positive k)
  simp only [ratio,cost,Complex.normSq_eq_norm_sq]
  rw [log_div ht.ne' hk.ne',log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_pow,log_pow]
  push_cast
  ring

theorem ratio_mean (hv : Valid s q A) (h : Slopes s i q A z) (pick : Choice → Fin 3 → Fin 3) :
    avg (fun e t => ratio (signed z e) (pick e t) t) ≤ limit s q A - log (s.V i:ℝ)/6 := by
  have hh : avg (fun e t => ratio (signed z e) (pick e t) t) ≤
      avg (fun e t => (log (C s i q A)+limit s q A) - 1/2*measured s i z e t) := by
    apply avg_mono
    intro e t
    have he : Slopes s i q A (signed z e) := h.signed e
    rw [log_ratio hv he,measured]
    linarith only [log_cost hv he (pick e t)]
  have he : avg (fun e t => 1/2*measured s i z e t) = 1/2*avg (measured s i z) := by
    simp only [avg,mean_mul]
    ring
  rw [avg_sub,avg_const,he,measured_mean hv h] at hh
  linarith only [hh]

end
end Rudin.Distances.Arch
