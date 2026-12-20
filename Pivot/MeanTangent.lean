module

public import Pivot.MeanArch
public import Pivot.MeanSelect

@[expose] public section

/-! B3 (12) and its supporting plane at four equal consecutive gaps. -/
set_option autoImplicit false
noncomputable section
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open Real RudinPivot
open scoped Classical

namespace RudinMean

def windowBound (a b c d : ℝ) : ℝ :=
  2.020 + (6-α-4/3)*log 2 - 0.011595*log 3 +
    α * pivotLogs a b c d + pairLogs a b c d/4 + log (spanMean a b c d)/2

def WindowGoal : Prop :=
  ∀ (q a : ℕ), 0 < q → 0 < a → q.Coprime a → ∀ n : Fin 5 → ℕ,
    StrictMono n → RudinWindow.OddHits q a n →
    0.011595*log (q:ℝ) ≤ windowBound (gap n 0) (gap n 1) (gap n 2) (gap n 3)

lemma pivotStep {q L : ℕ} (D : Data q L) (strong : 3*q < D.b^2) :
    log 3 + log (q:ℝ) ≤ 2*log (D.b:ℝ) := by
  have hq := D.step
  have h := log_le_log (by positivity : (0:ℝ) < 3*q)
    (show (3:ℝ)*q ≤ (D.b:ℝ)^2 by exact_mod_cast strong.le)
  rw [log_mul (by norm_num) (by positivity),log_pow,Nat.cast_ofNat] at h
  exact h

lemma oneWindow (hBridge : ∀ {q L : ℕ} (D : Data q L), BridgeGoal D)
    (hLocal : ∀ {q L : ℕ} (D : Data q L), LocalGoal D) : WindowGoal := by
  intro q a hq ha cop n mono hits
  obtain ⟨D,odd,strong,d0,d1,d2,d3⟩ := penultimateOdd n q a hq ha cop mono hits
  obtain ⟨hs,b,c,s⟩ := blockValues n mono D d0 d1 d2 d3
  obtain ⟨d,hd⟩ := D.rootsExist
  have h := hBridge D d _ hd (hLocal D odd) (arch D hs d hd)
  rw [b,c,s] at h
  unfold RudinMean.penalty E at h
  unfold windowBound
  unfold α at h ⊢
  linarith only [h,pivotStep D strong]

def reference (x : ℝ) : ℝ := 2.020 + (17/3)*log 2 + (5/4)*log 3 + 4.04638*log x

lemma scaledTangent {x y r : ℝ} (hx : 0 < x) (hy : 0 < y) (hr : 0 < r) :
    x*log y ≤ x*(log r + log x) + y/r - x := by
  have h := mul_le_mul_of_nonneg_left (RudinWindow.tangent hy (mul_pos hr hx)) hx.le
  rw [log_mul hr.ne' hx.ne',mul_add,mul_sub,mul_one,
    show x*(y/(r*x)) = y/r by field_simp] at h
  linarith only [h]

lemma pivotTangent {x a b c d : ℝ} (hx : 0 < x) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) :
    x * pivotLogs a b c d ≤
      x * (log 3 + log 2 + 4*log x) +
      (a-x)/3 + 5*(b-x)/6 + 11*(c-x)/6 + (d-x) := by
  have w0 := scaledTangent hx (by positivity : 0 < a+b+c) (by norm_num : (0:ℝ)<3)
  have w1 := scaledTangent hx (by positivity : 0 < b+c) (by norm_num : (0:ℝ)<2)
  have w2 := scaledTangent hx hc (by norm_num : (0:ℝ)<1)
  have w3 := scaledTangent hx hd (by norm_num : (0:ℝ)<1)
  rw [log_one] at w2 w3
  unfold pivotLogs
  linarith only [w0,w1,w2,w3]

lemma pairTangent {x a b c d : ℝ} (hx : 0 < x) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) :
    x * pairLogs a b c d ≤
      x * (log 3 + 4*log 2 + 6*log x) +
      7*(a-x)/4 + 25*(b-x)/12 + 13*(c-x)/12 + 13*(d-x)/12 := by
  have w0 := scaledTangent hx ha (by norm_num : (0:ℝ)<1)
  have w1 := scaledTangent hx (by positivity : 0 < c+d) (by norm_num : (0:ℝ)<2)
  have w2 := scaledTangent hx (by positivity : 0 < a+b) (by norm_num : (0:ℝ)<2)
  have w3 := scaledTangent hx (by positivity : 0 < b+c+d) (by norm_num : (0:ℝ)<3)
  have w4 := scaledTangent hx (by positivity : 0 < a+b+c+d) (by norm_num : (0:ℝ)<4)
  have w5 := scaledTangent hx hb (by norm_num : (0:ℝ)<1)
  rw [log_one] at w0 w5
  have four : log 4 = 2*log 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num,log_pow,Nat.cast_ofNat]
  rw [four] at w4
  unfold pairLogs
  linarith only [w0,w1,w2,w3,w4,w5]

def weightA : ℝ := α/3 + 25/48
def weightB : ℝ := 5*α/6 + 33/48
def weightC : ℝ := 11*α/6 + 21/48
def weightD : ℝ := α + 17/48

lemma windowTangent {x a b c d : ℝ} (hx : 0 < x) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) :
    x * windowBound a b c d ≤
      x * reference x + weightA*(a-x) + weightB*(b-x) +
        weightC*(c-x) + weightD*(d-x) := by
  have pos : 0 < spanMean a b c d := by unfold spanMean; positivity
  have w := scaledTangent hx pos (by norm_num : (0:ℝ)<3)
  have u := pivotTangent hx ha hb hc hd
  have v := pairTangent hx ha hb hc hd
  unfold windowBound reference weightA weightB weightC weightD α
  unfold spanMean at w ⊢
  linarith only [u,v,w]

end RudinMean
