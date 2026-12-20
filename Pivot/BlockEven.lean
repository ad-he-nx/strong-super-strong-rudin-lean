module

public import Pivot.Total
public import Pivot.BlockTwo

@[expose] public section

set_option autoImplicit false
noncomputable section
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Beal.Cyclic.Fiber
open Real
open scoped Classical
namespace RudinPivot.Data

variable {q L : ℕ} (D : Data q L)

lemma primeBlock : HasPrimeSum D.blockGain
    (0.02319 * log D.b - 1.011595 * D.logB - D.logC/2 - 2*log 2) := by
  have b : HasPrimeSum D.e (log D.b) := HasPrimeSum.factorization _
  exact (((b.const_mul 0.02319).sub (D.primeB.const_mul 1.011595)).sub
    (D.primeC.div_const 2)).sub (HasPrimeSum.single Nat.prime_two 2)

include D in
theorem even_of_global (glo : Global Shape.Local) (even : 2 ∣ q) :
    0.011595 * log (q:ℝ) ≤ 1.011595 * D.logB + D.logC/2 + 6.588 +
      max 9 (log (7*(L:ℝ))) := by
  have p := D.largePos
  obtain ⟨d,hd⟩ := D.rootsExist
  have hg := transfer glo D.primeBlock (by positivity : 0 < 7*(L:ℝ)/2)
    (fun s => D.row (flip d s)) signCard
    (fun s => (hd.flipped s).good) hd.stable
    (fun σ s k => (hd.flipped s).arch σ k) (hd.localBlock even)
  rw [show 2*(7*(L:ℝ)/2)=7*L by ring] at hg
  have h : log 2 ≤ 0.694 := by beal_num
  linarith only [hg,D.log_step,h]

end RudinPivot.Data
