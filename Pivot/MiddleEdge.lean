module

public import Pivot.MiddleLog

@[expose] public section

/-! A two-point tail test for M4. Bound (K−1)/K by 63/64.
The remaining expression (K−5) log²(3 K² / 4) lies above its
tangent at the candidate K. This suffices to test just the endpoints. -/
set_option autoImplicit false
noncomputable section
namespace RudinMiddle
open RudinWindow

def logWindow (k : ℝ) := Real.log (2*(3*k^2/8))

def slope (k : ℝ) := (logWindow k)^2 + 4*(1-5/k)*logWindow k

theorem logWindow_scale {x : ℝ} (hx : 0<x) :
    logWindow x = Real.log (3/4)+2*Real.log x := by
  unfold logWindow
  rw [show 2*(3*x^2/8) = (3/4)*x^2 by ring,
    Real.log_mul (by norm_num) (by positivity),Real.log_pow,Nat.cast_ofNat]

theorem logWindow_pos {k : ℝ} (lo : 22≤k) : 0 ≤ logWindow k := by
  unfold logWindow
  apply Real.log_nonneg
  nlinarith only [lo]

theorem below_curve {x k : ℝ} (hx : 22≤x) (hk : 22≤k) :
    (k-5)*(logWindow k)^2 + slope k*(x-k) ≤ (x-5)*(logWindow x)^2 := by
  have px : 0 < x := by linarith only [hx]
  have pk : 0 < k := by linarith only [hk]
  have bg : 0 ≤ x-5 := by linarith only [hx]
  have z := logWindow_pos hk
  have first : 2*(1-k/x) ≤ logWindow x - logWindow k := by
    rw [logWindow_scale px,logWindow_scale pk]
    linarith only [tangent pk px]
  have second : (1-5/k)*(x-k) ≤ (x-5)*(1-k/x) := by
    have id : (x-5)*(1-k/x)-(1-5/k)*(x-k) = 5*(x-k)^2/(x*k) := by
      field_simp
      ring
    apply sub_nonneg.mp
    rw [id]
    positivity
  unfold slope
  linarith only [mul_le_mul_of_nonneg_left first (mul_nonneg bg z),
    mul_le_mul_of_nonneg_left second z,
    mul_nonneg bg (sq_nonneg (logWindow x - logWindow k))]

theorem end_test {k s c b u v : ℝ} (kl : 22≤k) (kh : k≤b)
    (sd : 4 ≤ s) (left : logWindow 22 ≤ u) (right : logWindow b ≤ v)
    (ll : (63/64)*(s-4)*(22-5)*u^2 < (22-1-s)*c^2)
    (rr : (63/64)*(s-4)*(b-5)*v^2 < (b-1-s)*c^2) :
    (63/64)*(s-4)*(k-5)*(logWindow k)^2 < (k-1-s)*c^2 := by
  have m : 0 ≤ (63/64)*(s-4) := mul_nonneg (by norm_num) (sub_nonneg.mpr sd)
  by_contra! rev
  rcases le_total ((63/64)*(s-4)*slope k) (c^2) with low|high
  · have t := below_curve (le_refl (22:ℝ)) kl
    have h := pow_le_pow_left₀ (logWindow_pos (le_refl _)) left 2
    linarith only [rev,ll,mul_le_mul_of_nonneg_left t m,mul_le_mul_of_nonneg_left h m,
      mul_nonneg (sub_nonneg.mpr kl) (sub_nonneg.mpr low)]
  · have t := below_curve (kl.trans kh) kl
    have h := pow_le_pow_left₀ (logWindow_pos (kl.trans kh)) right 2
    have g : 0 ≤ b-5 := by linarith only [kl,kh]
    linarith only [rev,rr,mul_le_mul_of_nonneg_left t m,
      mul_le_mul_of_nonneg_left h (mul_nonneg m g),
      mul_nonneg (sub_nonneg.mpr kh) (sub_nonneg.mpr high)]

theorem no_tail {k s c b u v w : ℝ} (kl : 22≤k) (kh : k≤b) (mx : b≤64)
    (sd : 4 ≤ s) (su : s≤17) (left : logWindow 22 ≤ u) (right : logWindow b ≤ v)
    (ll : (63/64)*(s-4)*(22-5)*u^2 < (22-1-s)*c^2)
    (rr : (63/64)*(s-4)*(b-5)*v^2 < (b-1-s)*c^2)
    (cp : 0 ≤ c) (wc : c≤w)
    (raw : k*(k-1-s)*w^2 ≤ (k-1)*(s-4)*(k-5)*(logWindow k)^2) : False := by
  have pos : 0 < k := by linarith only [kl]
  have bound := end_test kl kh sd left right ll rr
  have d : 0 ≤ k-1-s := by linarith only [kl,su]
  have g : 0 ≤ k-5 := by linarith only [kl]
  have up : k-1 ≤ 63/64*k := by linarith only [kh,mx]
  have f := mul_nonneg (mul_nonneg (sub_nonneg.mpr sd) g) (sq_nonneg (logWindow k))
  linarith only [raw,mul_lt_mul_of_pos_left bound pos,
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ cp wc 2) (mul_nonneg pos.le d),
    mul_le_mul_of_nonneg_right up f]

end RudinMiddle
