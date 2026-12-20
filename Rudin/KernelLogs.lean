/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.LogCert

@[expose] public section


/-! Rational bounds for the logarithms in the kernel comparison.
Each instance applies the same proved Taylor enclosure. -/
namespace Rudin.Profile
open Real

theorem kernel0 : -2536904630/1000000000 ≤ log (78625/993858) ∧ log (78625/993858) ≤ -2536904618/1000000000 := by
  have h := enclose (x:=78625/993858) (t:=132071/1125929) (k:=-4) (by norm_num) (by norm_num)
  norm_num [poly,rem] at h
  constructor <;> linarith only [h.1,h.2,log_two_gt_d9,log_two_lt_d9]

theorem kernel1 : -1540302180/1000000000 ≤ log (500/2333) ∧ log (500/2333) ≤ -1540302168/1000000000 := by
  have h := enclose (x:=500/2333) (t:=-333/4333) (k:=-2) (by norm_num) (by norm_num)
  norm_num [poly,rem] at h
  constructor <;> linarith only [h.1,h.2,log_two_gt_d9,log_two_lt_d9]

theorem kernel2 : -1226125615/1000000000 ≤ log (125/426) ∧ log (125/426) ≤ -1226125603/1000000000 := by
  have h := enclose (x:=125/426) (t:=37/463) (k:=-2) (by norm_num) (by norm_num)
  norm_num [poly,rem] at h
  constructor <;> linarith only [h.1,h.2,log_two_gt_d9,log_two_lt_d9]

theorem kernel3 : -1050795213/1000000000 ≤ log (46325/132486) ∧ log (46325/132486) ≤ -1050795201/1000000000 := by
  have h := enclose (x:=46325/132486) (t:=26407/158893) (k:=-2) (by norm_num) (by norm_num)
  norm_num [poly,rem] at h
  constructor <;> linarith only [h.1,h.2,log_two_gt_d9,log_two_lt_d9]

theorem kernel4 : -1030262717/1000000000 ≤ log (111/311) ∧ log (111/311) ≤ -1030262705/1000000000 := by
  have h := enclose (x:=111/311) (t:=-89/533) (k:=-1) (by norm_num) (by norm_num)
  norm_num [poly,rem] at h
  constructor <;> linarith only [h.1,h.2,log_two_gt_d9,log_two_lt_d9]

theorem kernel5 : -847154999/1000000000 ≤ log (1000/2333) ∧ log (1000/2333) ≤ -847154987/1000000000 := by
  have h := enclose (x:=1000/2333) (t:=-333/4333) (k:=-1) (by norm_num) (by norm_num)
  norm_num [poly,rem] at h
  constructor <;> linarith only [h.1,h.2,log_two_gt_d9,log_two_lt_d9]

theorem kernel6 : -846833507/1000000000 ≤ log (311100/725563) ∧ log (311100/725563) ≤ -846833495/1000000000 := by
  have h := enclose (x:=311100/725563) (t:=-103363/1347763) (k:=-1) (by norm_num) (by norm_num)
  norm_num [poly,rem] at h
  constructor <;> linarith only [h.1,h.2,log_two_gt_d9,log_two_lt_d9]

theorem kernel7 : -677778766/1000000000 ≤ log (504625/993858) ∧ log (504625/993858) ≤ -677778754/1000000000 := by
  have h := enclose (x:=504625/993858) (t:=3848/500777) (k:=-1) (by norm_num) (by norm_num)
  norm_num [poly,rem] at h
  constructor <;> linarith only [h.1,h.2,log_two_gt_d9,log_two_lt_d9]

theorem kernel8 : -532978434/1000000000 ≤ log (125/213) ∧ log (125/213) ≤ -532978422/1000000000 := by
  have h := enclose (x:=125/213) (t:=37/463) (k:=-1) (by norm_num) (by norm_num)
  norm_num [poly,rem] at h
  constructor <;> linarith only [h.1,h.2,log_two_gt_d9,log_two_lt_d9]

theorem kernel9 : -441475552/1000000000 ≤ log (200/311) ∧ log (200/311) ≤ -441475540/1000000000 := by
  have h := enclose (x:=200/311) (t:=89/711) (k:=-1) (by norm_num) (by norm_num)
  norm_num [poly,rem] at h
  constructor <;> linarith only [h.1,h.2,log_two_gt_d9,log_two_lt_d9]

theorem kernel10 : -347329088/1000000000 ≤ log (301/426) ∧ log (301/426) ≤ -347329076/1000000000 := by
  have h := enclose (x:=301/426) (t:=44/257) (k:=-1) (by norm_num) (by norm_num)
  norm_num [poly,rem] at h
  constructor <;> linarith only [h.1,h.2,log_two_gt_d9,log_two_lt_d9]

theorem kernel11 : -241201030/1000000000 ≤ log (1833/2333) ∧ log (1833/2333) ≤ -241201018/1000000000 := by
  have h := enclose (x:=1833/2333) (t:=-250/2083) (k:=0) (by norm_num) (by norm_num)
  norm_num [poly,rem] at h
  constructor <;> linarith only [h.1,h.2,log_two_gt_d9,log_two_lt_d9]

theorem kernel12 : -153847060/1000000000 ≤ log (622100/725563) ∧ log (622100/725563) ≤ -153847048/1000000000 := by
  have h := enclose (x:=622100/725563) (t:=-103463/1347663) (k:=0) (by norm_num) (by norm_num)
  norm_num [poly,rem] at h
  constructor <;> linarith only [h.1,h.2,log_two_gt_d9,log_two_lt_d9]

theorem kernel13 : -65590764/1000000000 ≤ log (124075/132486) ∧ log (124075/132486) ≤ -65590752/1000000000 := by
  have h := enclose (x:=124075/132486) (t:=-8411/256561) (k:=0) (by norm_num) (by norm_num)
  norm_num [poly,rem] at h
  constructor <;> linarith only [h.1,h.2,log_two_gt_d9,log_two_lt_d9]

theorem kernel14 : 194181222/1000000000 ≤ log (2833/2333) ∧ log (2833/2333) ≤ 194181234/1000000000 := by
  have h := enclose (x:=2833/2333) (t:=250/2583) (k:=0) (by norm_num) (by norm_num)
  norm_num [poly,rem] at h
  constructor <;> linarith only [h.1,h.2,log_two_gt_d9,log_two_lt_d9]

theorem kernel15 : 251671629/1000000000 ≤ log (400/311) ∧ log (400/311) ≤ 251671641/1000000000 := by
  have h := enclose (x:=400/311) (t:=89/711) (k:=0) (by norm_num) (by norm_num)
  norm_num [poly,rem] at h
  constructor <;> linarith only [h.1,h.2,log_two_gt_d9,log_two_lt_d9]

theorem kernel16 : 257295457/1000000000 ≤ log (551/426) ∧ log (551/426) ≤ 257295469/1000000000 := by
  have h := enclose (x:=551/426) (t:=125/977) (k:=0) (by norm_num) (by norm_num)
  norm_num [poly,rem] at h
  constructor <;> linarith only [h.1,h.2,log_two_gt_d9,log_two_lt_d9]

theorem kernel17 : 496576672/1000000000 ≤ log (511/311) ∧ log (511/311) ≤ 496576684/1000000000 := by
  have h := enclose (x:=511/311) (t:=-111/1133) (k:=1) (by norm_num) (by norm_num)
  norm_num [poly,rem] at h
  constructor <;> linarith only [h.1,h.2,log_two_gt_d9,log_two_lt_d9]

end Rudin.Profile
