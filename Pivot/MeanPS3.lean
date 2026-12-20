module

public import Pivot.MeanWindows

@[expose] public section

/-! B3. Exact comparison to the original averaged five-window target. -/
set_option autoImplicit false
noncomputable section
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open Real RudinPivot
open scoped Classical

namespace RudinMean

variable {K : ℕ}

lemma meanStepSmall (lo : 13 ≤ K) (hi : K ≤ 1999) : meanStep K ≤ 768 := by
  have l : (13:ℝ) ≤ K := by exact_mod_cast lo
  have h : (K:ℝ) ≤ 1999 := by exact_mod_cast hi
  have loss := mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr h)
  rw [meanStep,div_le_iff₀ (countPositive lo),Nat.cast_sub (by omega : 4 ≤ K),
    Nat.cast_ofNat,RudinWindow.Y]
  linarith only [loss,l]

lemma meanStepComparison (lo : 13 ≤ K) : meanStep K ≤ RudinWindow.T K := by
  have l : (13:ℝ) ≤ K := by exact_mod_cast lo
  rw [meanStep,RudinWindow.T,Nat.cast_sub (by omega : 4 ≤ K),Nat.cast_ofNat]
  exact div_le_div_of_nonneg_left (by unfold RudinWindow.Y; positivity)
    (by linarith only [l]) (by linarith only [l])

lemma referenceBound (lo : 13 ≤ K) (hi : K ≤ 1999) :
    reference (meanStep K) ≤ RudinWindow.avg K := by
  have l : (13:ℝ) ≤ K := by exact_mod_cast lo
  have p : 1 ≤ RudinWindow.Y K := by
    unfold RudinWindow.Y
    linarith only [sq_nonneg ((K:ℝ)-13),l]
  have tail : 0 ≤ log (RudinWindow.Y K)/((K:ℝ)-5) :=
    div_nonneg (Real.log_nonneg p) (by linarith only [l])
  have nine : log 9 = 2*log 3 := by
    rw [show (9:ℝ) = 3^2 by norm_num,log_pow,Nat.cast_ofNat]
  have three : log 3 ≤ 2.207/2 := by linarith only [nine,RudinWindow.nine_upper]
  have cap := log_le_log (meanStepPositive lo) (meanStepSmall lo hi)
  rw [show (768:ℝ) = 3*2^8 by norm_num,log_mul (by norm_num) (by norm_num),
    log_pow,Nat.cast_ofNat] at cap
  have increase := log_le_log (meanStepPositive lo) (meanStepComparison lo)
  unfold reference RudinWindow.avg
  rw [nine]
  linarith only [cap,three,tail,increase,RudinWindow.two_le,RudinWindow.two_ge]

theorem ps3 (hBridge : ∀ {q L : ℕ} (D : Data q L), BridgeGoal D)
    (hLocal : ∀ {q L : ℕ} (D : Data q L), LocalGoal D) : RudinWindow.PS3 := by
  intro K q a lo hi hq ha cop n mono thin hits
  exact (averageBound (oneWindow hBridge hLocal) lo hq ha cop n mono thin hits).trans
    (referenceBound lo hi)

end RudinMean
