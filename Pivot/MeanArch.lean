module

public import Pivot.MeanMatchings
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section

/-! B3 (11). Average the logarithm over signs at each embedding and rotation. -/
set_option autoImplicit false
noncomputable section
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open Real RudinPivot
open scoped Classical

namespace RudinMean

lemma rootsLog {x y B : ℝ} (hx : 0 < x) (hy : 0 < y) (hb : 0 < B) :
    2*log (√x + √y) ≤ log (2*B) + ((x+y)/B - 1) := by
  have sq : (√x + √y)^2 ≤ 2*(x+y) := by
    linarith only [sq_nonneg (√x-√y),sq_sqrt hx.le,sq_sqrt hy.le]
  have h := log_le_log (by positivity) sq
  have u := RudinWindow.tangent (by positivity : 0 < x+y) hb
  rw [log_pow,Nat.cast_ofNat,log_mul (by norm_num) (by positivity)] at h
  rw [log_mul (by norm_num) hb.ne']
  linarith only [h,u]

lemma rootsMean (x y : Sign → ℝ) {B : ℝ}
    (hx : ∀ s, 0 < x s) (hy : ∀ s, 0 < y s) (hb : 0 < B)
    (ux : ∑ s, x s ≤ 8*B) (uy : ∑ s, y s ≤ 8*B) :
    (∑ s, log (√(x s)+√(y s))) ≤ 8*log (2*B) := by
  have h := Finset.sum_le_sum (s:=Finset.univ)
    (fun s _ => rootsLog (hx s) (hy s) hb)
  simp only [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ← Finset.sum_div,Finset.sum_const,Finset.card_univ,signCard,
    nsmul_eq_mul,Nat.cast_ofNat] at h
  have z : ((∑ s, x s) + ∑ s, y s)/B ≤ 16 := by
    apply (div_le_iff₀ hb).mpr
    linarith only [ux,uy]
  linarith only [h,z]

def triangleMean (u v t : ℝ) : ℝ :=
  log (√u+√v) - (log u + log v + log t)/6

variable {q L : ℕ} {D : Data q L}

lemma triAverage (hs : shape D) (x y z : Sign → ℝ)
    (hx : ∀ s, 0 < x s) (hy : ∀ s, 0 < y s)
    (ux : (∑ s, x s) ≤ 8*((D.b:ℝ)^2 * S D))
    (uy : (∑ s, y s) ≤ 8*((D.b:ℝ)^2 * S D))
    (e : (∑ s, (log (x s) + log (y s) + log (z s))) = 96*log D.b + 8*D.logC) :
    (∑ s, triangleMean (x s) (y s) (z s)) ≤
      16*(log 2 + log (S D/2)/2 - D.logC/12) := by
  have hp := sPositive hs
  have bp : 0 < (D.b:ℝ) := by exact_mod_cast D.pos
  have h := rootsMean x y (B := (D.b:ℝ)^2 * S D) hx hy (by positivity) ux uy
  rw [log_mul (by norm_num) (by positivity),log_mul (by positivity) hp.ne',
    log_pow,Nat.cast_ofNat] at h
  unfold triangleMean
  rw [Finset.sum_sub_distrib,← Finset.sum_div,e,log_div hp.ne' (by norm_num)]
  linarith only [h]

lemma rotateLog (x y z : Sign → ℝ) {r : ℝ}
    (e : (∑ s, (log (x s) + log (y s) + log (z s))) = r) :
    (∑ s, (log (y s) + log (z s) + log (x s))) = r := by
  simp only [Finset.sum_add_distrib] at e ⊢
  linarith only [e]

theorem arch (D : Data q L) : ArchGoal D := by
  intro hs d hd σ k
  let f := σ ∘ d
  have r : D.Roots f := hd.map σ
  let u : Sign → ℝ := fun s => ‖D.u (flip f s)‖
  let v : Sign → ℝ := fun s => ‖D.v (flip f s)‖
  let t : Sign → ℝ := fun s => ‖D.t (flip f s)‖
  have up : ∀ s, 0 < u s := fun s => norm_pos_iff.mpr (r.flipped s).u_ne
  have vp : ∀ s, 0 < v s := fun s => norm_pos_iff.mpr (r.flipped s).v_ne
  have tp : ∀ s, 0 < t s := fun s => norm_pos_iff.mpr (r.flipped s).t_ne
  obtain ⟨hu,hv,ht⟩ := allMatchings hs r
  have e := matchingLogMean r
  have e' := rotateLog u v t e
  have e'' := rotateLog v t u e'
  obtain rfl|rfl|rfl : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  · simpa only [F,T,Tri.rot,Data.row,D.mapU,D.mapV,D.mapT,Data.sign_map,
      triangleMean,u,v,t,f] using triAverage hs u v t up vp hu hv e
  · simpa only [F,T,Tri.rot,Data.row,D.mapU,D.mapV,D.mapT,Data.sign_map,
      triangleMean,u,v,t,f] using triAverage hs v t u vp tp hv ht e'
  · simpa only [F,T,Tri.rot,Data.row,D.mapU,D.mapV,D.mapT,Data.sign_map,
      triangleMean,u,v,t,f] using triAverage hs t u v tp up ht hu e''

end RudinMean
