/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Center
public import Rudin.Wild
public import Rudin.LogBounds

@[expose] public section


namespace Rudin.Distances
open Real

noncomputable def small (x : ℕ) : ℝ :=
  (x.factorization 2:ℝ)*log 2 + (x.factorization 3:ℝ)*log 3

theorem small_nonneg (x : ℕ) : 0 ≤ small x := by unfold small; positivity

theorem small_mono {x y : ℕ} (h₂ : x.factorization 2 ≤ y.factorization 2)
    (h₃ : x.factorization 3 ≤ y.factorization 3) : small x ≤ small y := by
  unfold small
  gcongr

theorem small_mul {x y : ℕ} (hx : 0 < x) (hy : 0 < y) : small (x*y) = small x + small y := by
  unfold small
  rw [Nat.factorization_mul hx.ne' hy.ne']
  simp only [Finsupp.add_apply,Nat.cast_add]
  ring

theorem seven_floor : 1.9458 ≤ log 7 := by
  simpa only [Nat.cast_one,Nat.cast_ofNat,log_one,sub_zero] using
    Signs.log_floor (n:=7) (d:=1) (a:=233) (b:=83) (x:=1.9458) (by decide)
      (by decide) (by decide +kernel) (by norm_num)

namespace Shape
variable (s : Shape) (i : Fin 3)

theorem low : 5*log 2 + 2*log 3 ≤ small (s.U i) + small (s.V i) := by
  obtain ⟨hu,hv⟩ := s.pos_UV i
  rw [←small_mul hu hv,product]
  have hw : 0 < ten s.a s.b s.c s.d := by rw [←s.product i]; exact mul_pos hu hv
  obtain ⟨h₂,h₃⟩ := wild s.a s.b s.c s.d
  have hh := (Nat.prime_two.pow_dvd_iff_le_factorization hw.ne').mp h₂
  have hh' := (Nat.prime_three.pow_dvd_iff_le_factorization hw.ne').mp h₃
  unfold small
  gcongr
  · exact_mod_cast hh
  · exact_mod_cast hh'

theorem high {D : ℕ} (hd : s.span ≤ D) :
    log (s.U i:ℝ) + log (s.V i:ℝ) ≤
      10*log (D:ℝ) + (3*log 3 - 7*log 7 - 8*log 2)/2 := by
  obtain ⟨hu,hv⟩ := s.pos_UV i
  have hp := s.pos.trans_le hd
  have hh : 7^7*2^8*(s.U i*s.V i)^2 ≤ 3^3*D^20 := by
    rw [s.product]
    exact (sharp _ _ _ _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hd _))
  have hl := log_le_log (by positivity : 0 < (7:ℝ)^7*2^8*((s.U i:ℝ)*s.V i)^2)
    (by exact_mod_cast hh : (7:ℝ)^7*2^8*((s.U i:ℝ)*s.V i)^2 ≤ 3^3*(D:ℝ)^20)
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow,
    log_mul (by positivity) (by positivity),log_pow,log_pow] at hl
  push_cast at hl
  linarith only [hl]

theorem central {D : ℕ} (hd : s.span ≤ D) :
    log (s.U i:ℝ) ≤ 4*log (D:ℝ) - (8*log 2 - 3*log 3) := by
  have hu := (s.pos_UV i).1
  have hp := s.pos.trans_le hd
  have hh : 2^8*s.U i ≤ 3^3*D^4 :=
    (s.split i).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hd _))
  have hl := log_le_log (by positivity : 0 < (2:ℝ)^8*s.U i)
    (by exact_mod_cast hh : (2:ℝ)^8*s.U i ≤ 3^3*(D:ℝ)^4)
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_pow,log_pow] at hl
  push_cast at hl
  linarith only [hl]

noncomputable def data (q A : ℕ) (M h : ℝ) : Averages where
  X := log (s.value q A i:ℝ)/2
  M := M
  height := h
  K := small (s.value q A i)/2
  Us := small (s.U i)
  Ug := log (s.U i:ℝ) - small (s.U i)
  Vs := small (s.V i)
  Vg := log (s.V i:ℝ) - small (s.V i)

theorem root_log {q A : ℕ} (hq : 0 < q) (ha : 0 < A) :
    log (q:ℝ) < log (s.value q A i:ℝ) := by
  have h : q ≤ q*s.location i := Nat.le_mul_of_pos_right _ (s.interior i).1
  exact log_lt_log (by positivity) (by exact_mod_cast (show q < s.value q A i by unfold value; omega))

end Shape
end Rudin.Distances
