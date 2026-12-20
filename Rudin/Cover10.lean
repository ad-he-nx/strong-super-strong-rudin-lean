/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Cover9
public import Rudin.List10
public import Rudin.Part10_00
public import Rudin.Part10_01
public import Rudin.Part10_02
public import Rudin.Part10_03
public import Rudin.Part10_04
public import Rudin.Part10_05
public import Rudin.Part10_06

@[expose] public section


namespace Rudin
open Elliptic Elliptic.Tables

set_option maxHeartbeats 16000000
set_option maxRecDepth 16384

theorem rows10 : Row.Extension.mask (list10 ++ corners10) = bits10 := by decide +kernel

theorem short10 : ShortExclusion 10 := by
  apply Row.Extension.by_branches (Row.Extension.checkedAppend checked10 symm10) (by decide) before10 (by decide) rows10
  intro x y hx hx' hy hy'
  rw [show Row.tip 10 1 = 4 by decide] at hx'
  rw [show Row.tip 10 2 = 13 by decide] at hy'
  rcases (by omega : x=1 ∨ x=2 ∨ x=3 ∨ x=4) with rfl|rfl|rfl|rfl
  · rcases (by omega : y=2 ∨ y=3 ∨ y=4 ∨ y=5 ∨ y=6 ∨ y=7 ∨ y=8 ∨ y=9 ∨ y=10 ∨ y=11 ∨ y=12 ∨ y=13) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact check10_1_2
    · exact check10_1_3
    · exact check10_1_4
    · exact check10_1_5
    · exact check10_1_6
    · exact check10_1_7
    · exact check10_1_8
    · exact check10_1_9
    · exact check10_1_10
    · exact check10_1_11
    · exact check10_1_12
    · exact check10_1_13
  · rcases (by omega : y=3 ∨ y=4 ∨ y=5 ∨ y=6 ∨ y=7 ∨ y=8 ∨ y=9 ∨ y=10 ∨ y=11 ∨ y=12 ∨ y=13) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact check10_2_3
    · exact check10_2_4
    · exact check10_2_5
    · exact check10_2_6
    · exact check10_2_7
    · exact check10_2_8
    · exact check10_2_9
    · exact check10_2_10
    · exact check10_2_11
    · exact check10_2_12
    · exact check10_2_13
  · rcases (by omega : y=4 ∨ y=5 ∨ y=6 ∨ y=7 ∨ y=8 ∨ y=9 ∨ y=10 ∨ y=11 ∨ y=12 ∨ y=13) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact check10_3_4
    · exact check10_3_5
    · exact check10_3_6
    · exact check10_3_7
    · exact check10_3_8
    · exact check10_3_9
    · exact check10_3_10
    · exact check10_3_11
    · exact check10_3_12
    · exact check10_3_13
  · rcases (by omega : y=5 ∨ y=6 ∨ y=7 ∨ y=8 ∨ y=9 ∨ y=10 ∨ y=11 ∨ y=12 ∨ y=13) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact check10_4_5
    · exact check10_4_6
    · exact check10_4_7
    · exact check10_4_8
    · exact check10_4_9
    · exact check10_4_10
    · exact check10_4_11
    · exact check10_4_12
    · exact check10_4_13

theorem before11 : Before 11 := before10.extend short10

end Rudin
