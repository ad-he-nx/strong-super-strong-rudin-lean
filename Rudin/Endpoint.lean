/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.SignData

@[expose] public section


/-! The zeroth sign moment bounds the actual endpoint square, with
no restrictions on the step size or on the number of columns. -/
namespace Rudin
open Finset Signs Real

variable {n : ℕ} {a q : ℤ} {v : ℕ → ℕ}

theorem Rival.endpoint (r : Rival n q a v) :
    log ((q:ℝ)*v n+a) ≤ 2*log (v n:ℝ)+log (q.natAbs:ℝ)+log (q.natAbs:ℝ)/n := by
  obtain ⟨Q,u,c,hp,hq,_,he,_,h⟩ := r.signsystem
  have hh := Signs.sum_pairs (I:=range (n+1)) (A:=log (Q:ℝ))
    (B:=2*log (2*v n:ℝ)-c) (F:=gram Q.primeFactors (wt Q) u)
    (fun i _ => (diag _ _ _ _).trans (wt_sum hp)) (fun i hi j hj hn => (h i hi j hj hn).2.2)
  have ht := (Signs.nonneg _ wt_nonneg _).trans hh
  rw [card_range] at ht
  push_cast at ht
  have hn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by have := r.many; omega)
  have hv : (0:ℝ) < v n := by
    exact_mod_cast (show 0 < v n by have := r.rise 0 n (by have := r.many; omega) le_rfl; omega)
  have hc := nonneg_of_mul_nonneg_right ht (by positivity)
  have hl := log_le_log (by exact_mod_cast hp : 0 < (Q:ℝ))
    (by exact_mod_cast hq : (Q:ℝ) ≤ q.natAbs)
  have hq' : ((q.natAbs:ℕ):ℝ) = (q:ℝ) := by
    rw [←Int.cast_natCast,Int.natAbs_of_nonneg (by have := r.step; omega : 0 ≤ q)]
  rw [log_mul (by norm_num) hv.ne'] at hc
  rw [hq'] at hl ⊢
  rw [←sub_le_iff_le_add',le_div_iff₀ hn]
  linarith only [hc,hl,congrArg (fun x : ℝ => n*x) he]

theorem Rival.log_value (r : Rival n q a v) {j : ℕ} (hj : j ≤ v n) :
    log ((q:ℝ)*j+a) ≤ 2*log (v n:ℝ)+log (q.natAbs:ℝ)+log (q.natAbs:ℝ)/n := by
  have ha := r.positive
  have hq : 0 < q := by have := r.step; omega
  apply le_trans _ r.endpoint
  apply log_le_log (by positivity)
  gcongr

end Rudin
