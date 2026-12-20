module

public import Pivot.Arch
public import Pivot.Two

@[expose] public section
set_option autoImplicit false

noncomputable section
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Beal.Cyclic.Fiber
open Real
open scoped Classical
namespace RudinPivot


namespace Data
variable {q L : ℕ} (D : Data q L)

def logB := fourSum (fun i => log (D.D i).natAbs)
def logC := sixSum (fun i j => log (D.D j - D.D i).natAbs)

lemma primeB : HasPrimeSum D.R D.logB := by
  have t (i : Idx) : HasPrimeSum (fun p => D.r p i) (log (D.D i).natAbs) :=
    HasPrimeSum.factorization _
  exact (((t 0).add (t 1)).add (t 2)).add (t 3)

lemma primeC : HasPrimeSum D.G D.logC := by
  have t (i j : Idx) : HasPrimeSum (fun p => D.gap p i j) (log (D.D j-D.D i).natAbs) :=
    HasPrimeSum.factorization _
  exact (((t 0 1).add (t 2 3)).add ((t 0 2).add (t 1 3))).add ((t 0 3).add (t 1 2))

lemma logB_le : D.logB ≤ 4 * log L := by
  have h (i : Idx) : log (D.D i).natAbs ≤ log L := by
    apply Real.log_le_log
    · exact_mod_cast Int.natAbs_pos.mpr (D.nz i)
    exact_mod_cast D.small i
  unfold logB fourSum
  linarith only [h 0,h 1,h 2,h 3]

lemma logC_le : D.logC ≤ 6 * log L := by
  have h (i j : Idx) (ij : i ≠ j) : log (D.D j-D.D i).natAbs ≤ log L := by
    apply Real.log_le_log
    · exact_mod_cast Int.natAbs_pos.mpr (D.sep_ne ij)
    exact_mod_cast D.sep j i
  unfold logC sixSum
  linarith only [h 0 1 (by decide),h 2 3 (by decide),h 0 2 (by decide),
    h 1 3 (by decide),h 0 3 (by decide),h 1 2 (by decide)]

lemma primeGain : HasPrimeSum D.gain
    (0.02319 * log D.b - 1.011595 * D.logB - D.logC/2 - penalty L * log 2) := by
  have b : HasPrimeSum D.e (log D.b) := HasPrimeSum.factorization _
  exact (((b.const_mul 0.02319).sub (D.primeB.const_mul 1.011595)).sub
    (D.primeC.div_const 2)).sub (HasPrimeSum.single Nat.prime_two (penalty L))

lemma penalty_log : penalty L * log 2 = 4*log 2 + (2/3 + 0.011595)*log L := by
  rw [penalty,lambda,add_mul,mul_assoc,div_mul_cancel₀ _ log2pos.ne']

lemma log_step : log q ≤ 2 * log D.b := by
  have p : 0 < (q:ℝ) := by exact_mod_cast D.step
  have t := Real.log_le_log p (show (q:ℝ) ≤ (D.b:ℝ)^2 by exact_mod_cast D.sizes.le)
  rw [log_pow] at t
  simpa using t

include D in
theorem estimate_of_global (glo : Global Shape.Local) :
    0.011595 * log (q:ℝ) ≤ 7.725*log (L:ℝ) + 8 + max 9 (log (7*(L:ℝ))) := by
  have p := D.largePos
  obtain ⟨d,hd⟩ := D.rootsExist
  have hg := transfer glo D.primeGain (by positivity : 0 < 7*(L:ℝ)/2)
    (fun s => D.row (flip d s)) signCard
    (fun s => (hd.flipped s).good) hd.stable
    (fun σ s k => (hd.flipped s).arch σ k) hd.localGain
  rw [penalty_log,show 2*(7*(L:ℝ)/2)=7*L by ring] at hg
  have log2 : log 2 ≤ 0.694 := by beal_num
  have pl : 0 ≤ log (L:ℝ) := Real.log_nonneg (by exact_mod_cast p)
  linarith only [hg,D.log_step,D.logB_le,D.logC_le,log2,pl]

end Data
end RudinPivot
