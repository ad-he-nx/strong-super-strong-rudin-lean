/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.LogCert

@[expose] public section


/-! Rational bounds for the logarithms in the rate comparison.
Each instance applies the same proved Taylor enclosure. -/
namespace Rudin.Profile
open Real

theorem rate0 : 64538515/1000000000 ≤ log (16/15) ∧ log (16/15) ≤ 64538527/1000000000 := by
  have h := enclose (x:=16/15) (t:=1/31) (k:=0) (by norm_num) (by norm_num)
  norm_num [poly,rem] at h
  constructor <;> linarith only [h.1,h.2,log_two_gt_d9,log_two_lt_d9]

theorem rate1 : 72167558/1000000000 ≤ log (12500000000/11629687323) ∧ log (12500000000/11629687323) ≤ 72167570/1000000000 := by
  have h := enclose (x:=12500000000/11629687323) (t:=870312677/24129687323) (k:=0) (by norm_num) (by norm_num)
  norm_num [poly,rem] at h
  constructor <;> linarith only [h.1,h.2,log_two_gt_d9,log_two_lt_d9]

theorem rate2 : 199466539/1000000000 ≤ log (500000000/409583813) ∧ log (500000000/409583813) ≤ 199466551/1000000000 := by
  have h := enclose (x:=500000000/409583813) (t:=90416187/909583813) (k:=0) (by norm_num) (by norm_num)
  norm_num [poly,rem] at h
  constructor <;> linarith only [h.1,h.2,log_two_gt_d9,log_two_lt_d9]

theorem rate3 : 258541577/1000000000 ≤ log (4047/3125) ∧ log (4047/3125) ≤ 258541589/1000000000 := by
  have h := enclose (x:=4047/3125) (t:=461/3586) (k:=0) (by norm_num) (by norm_num)
  norm_num [poly,rem] at h
  constructor <;> linarith only [h.1,h.2,log_two_gt_d9,log_two_lt_d9]

theorem rate4 : 287682066/1000000000 ≤ log (4/3) ∧ log (4/3) ≤ 287682078/1000000000 := by
  have h := enclose (x:=4/3) (t:=1/7) (k:=0) (by norm_num) (by norm_num)
  norm_num [poly,rem] at h
  constructor <;> linarith only [h.1,h.2,log_two_gt_d9,log_two_lt_d9]

theorem rate5 : 784650057/1000000000 ≤ log (3408/1555) ∧ log (3408/1555) ≤ 784650069/1000000000 := by
  have h := enclose (x:=3408/1555) (t:=149/3259) (k:=1) (by norm_num) (by norm_num)
  norm_num [poly,rem] at h
  constructor <;> linarith only [h.1,h.2,log_two_gt_d9,log_two_lt_d9]

theorem rate6 : 970230018/1000000000 ≤ log (20000000/7579917) ∧ log (20000000/7579917) ≤ 970230030/1000000000 := by
  have h := enclose (x:=20000000/7579917) (t:=2420083/17579917) (k:=1) (by norm_num) (by norm_num)
  norm_num [poly,rem] at h
  constructor <;> linarith only [h.1,h.2,log_two_gt_d9,log_two_lt_d9]

end Rudin.Profile
