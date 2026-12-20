/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Benchmark

@[expose] public section


/-! A full period cannot complete a first counterexample. At three
gaps the four-squares theorem gives 4 in place of the reference 5. -/
namespace Rudin

def baseline (n : ℕ) := if n = 3 then 4 else pos n

theorem baseline_le {r H : ℕ} (h : baseline r ≤ H) : 3*r^2 ≤ 8*H := by
  by_cases hr : r = 3
  · subst r
    simp [baseline] at h
    omega
  rw [baseline,ite_eq_right hr] at h
  have ha : 3*r+1 ≤ root r := by unfold root; omega
  nlinarith only [root_sq r,Nat.pow_le_pow_left ha 2,h,Nat.zero_le r]

theorem period_coeff {C q : ℕ} (hc : 2 ≤ C) (hq : 3 ≤ q)
    (hh : 15*C^2 ≤ 32*q) : 3*C^2 + 4*C ≤ 8*q := by
  by_cases hu : C ≤ 5
  · interval_cases C <;> norm_num at hh ⊢ <;> omega
  · nlinarith only [hh,show 6 ≤ C by omega]

theorem full_period {r H x C q : ℕ} (hc : 2 ≤ C) (he : Even C)
    (hq : 3*C^2 + 4*C ≤ 8*q) (h : baseline r ≤ H)
    (hx : q*H < x^2) : pos (r+C) < H+q+2*x := by
  have hroot : root (r+C) = root r + 3*C := by
    obtain ⟨k,hk⟩ := he
    unfold root
    omega
  have hinc : 8*pos (r+C) ≤ 8*pos r + (3*C^2+4*C)+6*C*r := by
    have hh := root_sq (r+C)
    rw [hroot] at hh
    have hu : root r ≤ 3*r+2 := by unfold root; omega
    linarith only [hh,root_sq r,Nat.mul_le_mul_right C hu]
  by_cases h3 : r = 3
  · subst r
    simp [baseline] at h
    rw [show pos 3 = 5 by decide] at hinc
    have h₁ : 4*q < x^2 := lt_of_le_of_lt (by rw [mul_comm]; exact Nat.mul_le_mul_left q h) hx
    have hh : 18*C+8 < 16*x := by
      by_contra! hle
      nlinarith only [h₁,hq,Nat.pow_le_pow_left hle 2,Nat.zero_le C]
    linarith
  · have hb := baseline_le h
    rw [baseline,ite_eq_right h3] at h
    have hh : 6*C*r < 16*x := by
      by_contra! hle
      have hh' : 3*C^2 ≤ 8*q := by omega
      nlinarith only [Nat.pow_le_pow_left hle 2,Nat.mul_le_mul hh' hb,hx]
    omega

theorem single_period {r H x q : ℕ} (hq : 2 ≤ q) (h : baseline r ≤ H)
    (hx : r < x) : pos (r+1) < H+q+2*x := by
  have h₁ : root (r+1) ≤ root r + 4 := by unfold root; omega
  have h₂ : root r ≤ 3*r+2 := by unfold root; omega
  have he : pos r ≤ H+1 := by
    by_cases hr : r = 3
    · subst r; rw [show pos 3 = 5 by decide]; simp [baseline] at h; omega
    rw [baseline,ite_eq_right hr] at h
    omega
  linarith only [Nat.pow_le_pow_left h₁ 2,h₂,root_sq r,root_sq (r+1),he,hq,hx,Nat.zero_le r]

end Rudin
