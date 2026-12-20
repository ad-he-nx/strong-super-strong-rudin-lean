/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Gamma
public import Rudin.KernelLogs
public import Rudin.ProfileRate

@[expose] public section


/-! The three frequency intervals. All nine ordered pairs contribute
to reflection and scalar contact. The ordinary interaction between
distinct intervals is counted once per unordered pair. -/
namespace Rudin.Profile
open Real
noncomputable section

structure Bin where
  l : ℝ
  h : ℝ
  order : ℝ

def L : Bin := ⟨1/T,1/b,1⟩
def M : Bin := ⟨1/b,1/a,2⟩
def H : Bin := ⟨1/a,1,1⟩

def F (u : ℝ) := u*log u

def diagonal (c : ℝ) (x : Bin) :=
  x.order^2 * (F x.h - F x.l - F (x.h-x.l) - c*(x.h-x.l))/2

def offDiag (x y : Bin) :=
  x.order*y.order * (F (y.h-x.l)-F (y.h-x.h)-F (y.l-x.l)+F (y.l-x.h))/2

def reflection (x y : Bin) :=
  x.order*y.order * (F (x.h+y.h)-F (x.h+y.l)-F (x.l+y.h)+F (x.l+y.l))/4

def contact (x y : Bin) (v : ℝ) := max 0 (min y.h (x.h/v)-max y.l (x.l/v))

def scalar (x y : Bin) :=
  x.order*y.order*((contact x y 2+contact x y 4)*log 2 + contact x y 3*log 3)

def interactions (x y : Bin) := reflection x y + scalar x y

def row (c : ℝ) (x : Bin) :=
  diagonal c x + interactions x L + interactions x M + interactions x H

def kernel (c : ℝ) :=
  ((row c L - offDiag L M - offDiag L H) + (row c M - offDiag M H) + row c H)/(2*R)

def Phi := kernel (eulerMascheroniConstant + log (2*π))

theorem mono (c d : ℝ) (h : c ≤ d) : kernel d ≤ kernel c := by
  have hh (x : Bin) (hx : x.l ≤ x.h) : row d x ≤ row c x := by
    unfold row diagonal
    have hu := mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hx)
    linarith only [mul_le_mul_of_nonneg_left hu (sq_nonneg x.order)]
  have he := hh L (by norm_num [L,T,b])
  have hf := hh M (by norm_num [M,b,a])
  have hg := hh H (by norm_num [H,a])
  unfold kernel
  apply div_le_div_of_nonneg_right _ (by have := mass_pos; positivity)
  linarith only [he,hf,hg]

set_option maxHeartbeats 2400000 in
theorem row0 : row 2.415 L - offDiag L M - offDiag L H < -0.2115374 := by
  norm_num [row,diagonal,interactions,offDiag,scalar,reflection,contact,L,M,H,T,a,b,F,
    max_def,min_def]
  linarith only [log_two_lt_d9,log_two_gt_d9,log_three_lt_d9,log_three_gt_d9,
    kernel0.1,kernel0.2,kernel1.1,kernel1.2,kernel2.1,kernel2.2,
    kernel3.1,kernel3.2,kernel4.1,kernel4.2,kernel5.1,kernel5.2,
    kernel6.1,kernel6.2,kernel7.1,kernel7.2,kernel8.1,kernel8.2,
    kernel9.1,kernel9.2,kernel10.1,kernel10.2,kernel11.1,kernel11.2,
    kernel12.1,kernel12.2,kernel13.1,kernel13.2,kernel14.1,kernel14.2,
    kernel15.1,kernel15.2,kernel16.1,kernel16.2,kernel17.1,kernel17.2]

set_option maxHeartbeats 2400000 in
theorem row1 : row 2.415 M - offDiag M H < -0.9019350 := by
  norm_num [row,diagonal,interactions,offDiag,scalar,reflection,contact,L,M,H,T,a,b,F,
    max_def,min_def]
  linarith only [log_two_lt_d9,log_two_gt_d9,log_three_lt_d9,log_three_gt_d9,
    kernel0.1,kernel0.2,kernel1.1,kernel1.2,kernel2.1,kernel2.2,
    kernel3.1,kernel3.2,kernel4.1,kernel4.2,kernel5.1,kernel5.2,
    kernel6.1,kernel6.2,kernel7.1,kernel7.2,kernel8.1,kernel8.2,
    kernel9.1,kernel9.2,kernel10.1,kernel10.2,kernel11.1,kernel11.2,
    kernel12.1,kernel12.2,kernel13.1,kernel13.2,kernel14.1,kernel14.2,
    kernel15.1,kernel15.2,kernel16.1,kernel16.2,kernel17.1,kernel17.2]

set_option maxHeartbeats 2400000 in
theorem row2 : row 2.415 H < 0.4166789 := by
  norm_num [row,diagonal,interactions,offDiag,scalar,reflection,contact,L,M,H,T,a,b,F,
    max_def,min_def]
  linarith only [log_two_lt_d9,log_two_gt_d9,log_three_lt_d9,log_three_gt_d9,
    kernel0.1,kernel0.2,kernel1.1,kernel1.2,kernel2.1,kernel2.2,
    kernel3.1,kernel3.2,kernel4.1,kernel4.2,kernel5.1,kernel5.2,
    kernel6.1,kernel6.2,kernel7.1,kernel7.2,kernel8.1,kernel8.2,
    kernel9.1,kernel9.2,kernel10.1,kernel10.2,kernel11.1,kernel11.2,
    kernel12.1,kernel12.2,kernel13.1,kernel13.2,kernel14.1,kernel14.2,
    kernel15.1,kernel15.2,kernel16.1,kernel16.2,kernel17.1,kernel17.2]

theorem kernel_bound : kernel 2.415 < -0.30686 := by
  unfold kernel
  rw [div_lt_iff₀ (by have := mass_pos; positivity : 0 < 2*R)]
  norm_num [R,T,a,b]
  linarith only [row0,row1,row2]

theorem phi_bound : Phi < -0.30686 :=
  (mono _ _ gamma_pi).trans_lt kernel_bound

end
end Rudin.Profile
