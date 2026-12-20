/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Cover7
public import Rudin.List8
public import Rudin.Branches

@[expose] public section


namespace Rudin
open Elliptic Elliptic.Tables

set_option maxHeartbeats 10000000
set_option maxRecDepth 8192

def bits8 : ℕ := 0x2800200100000002000004000000011280c000000000050000020001000000142000000400000000000002004048202020128000100880a04c00e00000000000044d18022060041040190d02a001100b06820d8092492080502010409d5320600481080c5000

theorem rows8 : Row.mask list8 = bits8 := by decide +kernel

private theorem check8_1_2 : Row.branch 8 bits8 1 2 = true := by decide +kernel
private theorem check8_1_3 : Row.branch 8 bits8 1 3 = true := by decide +kernel
private theorem check8_1_4 : Row.branch 8 bits8 1 4 = true := by decide +kernel
private theorem check8_1_5 : Row.branch 8 bits8 1 5 = true := by decide +kernel
private theorem check8_1_6 : Row.branch 8 bits8 1 6 = true := by decide +kernel
private theorem check8_1_7 : Row.branch 8 bits8 1 7 = true := by decide +kernel
private theorem check8_1_8 : Row.branch 8 bits8 1 8 = true := by decide +kernel
private theorem check8_1_9 : Row.branch 8 bits8 1 9 = true := by decide +kernel
private theorem check8_1_10 : Row.branch 8 bits8 1 10 = true := by decide +kernel

private theorem check8_2_3 : Row.branch 8 bits8 2 3 = true := by decide +kernel
private theorem check8_2_4 : Row.branch 8 bits8 2 4 = true := by decide +kernel
private theorem check8_2_5 : Row.branch 8 bits8 2 5 = true := by decide +kernel
private theorem check8_2_6 : Row.branch 8 bits8 2 6 = true := by decide +kernel
private theorem check8_2_7 : Row.branch 8 bits8 2 7 = true := by decide +kernel
private theorem check8_2_8 : Row.branch 8 bits8 2 8 = true := by decide +kernel
private theorem check8_2_9 : Row.branch 8 bits8 2 9 = true := by decide +kernel
private theorem check8_2_10 : Row.branch 8 bits8 2 10 = true := by decide +kernel

private theorem check8_3_4 : Row.branch 8 bits8 3 4 = true := by decide +kernel
private theorem check8_3_5 : Row.branch 8 bits8 3 5 = true := by decide +kernel
private theorem check8_3_6 : Row.branch 8 bits8 3 6 = true := by decide +kernel
private theorem check8_3_7 : Row.branch 8 bits8 3 7 = true := by decide +kernel
private theorem check8_3_8 : Row.branch 8 bits8 3 8 = true := by decide +kernel
private theorem check8_3_9 : Row.branch 8 bits8 3 9 = true := by decide +kernel
private theorem check8_3_10 : Row.branch 8 bits8 3 10 = true := by decide +kernel

theorem short8 : ShortExclusion 8 := by
  apply Row.by_branches before8 checked8 (by decide) (by decide) rows8
  intro x y hx hx' hy hy'
  rw [show Row.tip 8 1 = 3 by decide] at hx'
  rw [show Row.tip 8 2 = 10 by decide] at hy'
  rcases (by omega : x=1 ∨ x=2 ∨ x=3) with rfl|rfl|rfl
  · rcases (by omega : y=2 ∨ y=3 ∨ y=4 ∨ y=5 ∨ y=6 ∨ y=7 ∨ y=8 ∨ y=9 ∨ y=10) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact check8_1_2
    · exact check8_1_3
    · exact check8_1_4
    · exact check8_1_5
    · exact check8_1_6
    · exact check8_1_7
    · exact check8_1_8
    · exact check8_1_9
    · exact check8_1_10
  · rcases (by omega : y=3 ∨ y=4 ∨ y=5 ∨ y=6 ∨ y=7 ∨ y=8 ∨ y=9 ∨ y=10) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact check8_2_3
    · exact check8_2_4
    · exact check8_2_5
    · exact check8_2_6
    · exact check8_2_7
    · exact check8_2_8
    · exact check8_2_9
    · exact check8_2_10
  · rcases (by omega : y=4 ∨ y=5 ∨ y=6 ∨ y=7 ∨ y=8 ∨ y=9 ∨ y=10) with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact check8_3_4
    · exact check8_3_5
    · exact check8_3_6
    · exact check8_3_7
    · exact check8_3_8
    · exact check8_3_9
    · exact check8_3_10

theorem before9 : Before 9 := before8.extend short8

end Rudin
