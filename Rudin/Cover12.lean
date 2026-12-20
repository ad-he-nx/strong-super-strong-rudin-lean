/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Twelve
public import Rudin.List12
public import Rudin.Part12_00
public import Rudin.Part12_01
public import Rudin.Part12_02
public import Rudin.Part12_03
public import Rudin.Part12_04
public import Rudin.Part12_05
public import Rudin.Part12_06
public import Rudin.Part12_07
public import Rudin.Part12_08
public import Rudin.Part12_09
public import Rudin.Part12_10
public import Rudin.Part12_11
public import Rudin.Part12_12
public import Rudin.Part12_13
public import Rudin.Part12_14
public import Rudin.Part12_15
public import Rudin.Part12_16
public import Rudin.Part12_17
public import Rudin.Part12_18
public import Rudin.Part12_19
public import Rudin.Part12_20
public import Rudin.Part12_21
public import Rudin.Part12_22
public import Rudin.Part12_23
public import Rudin.Part12_24
public import Rudin.Part12_25
public import Rudin.Part12_26
public import Rudin.Part12_27
public import Rudin.Part12_28

@[expose] public section


namespace Rudin
open Elliptic Elliptic.Tables

set_option maxHeartbeats 16000000
set_option maxRecDepth 16384

theorem rows12 : Row.Extension.mask (list12 ++ corners12) = bits12 := by decide +kernel

theorem short12 : ShortExclusion 12 := by
  apply Row.Extension.by_branches (Row.Extension.checkedAppend checked12 symm12) (by decide) before12 (by decide) rows12
  intro x y hx hx' hy hy'
  rw [show Row.tip 12 1 = 5 by decide] at hx'
  rw [show Row.tip 12 2 = 16 by decide] at hy'
  rcases (by omega : x=1 ∨ x=2 ∨ x=3 ∨ x=4 ∨ x=5) with rfl|rfl|rfl|rfl|rfl
  · rcases (by omega : y=2 ∨ y=3 ∨ y=4 ∨ y=5 ∨ y=6 ∨ y=7 ∨ y=8 ∨ y=9 ∨ y=10 ∨ y=11 ∨ y=12 ∨ y=13 ∨ y=14 ∨ y=15 ∨ y=16) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact check12_1_2
    · exact check12_1_3
    · exact check12_1_4
    · exact check12_1_5
    · exact check12_1_6
    · exact check12_1_7
    · exact check12_1_8
    · exact check12_1_9
    · exact check12_1_10
    · exact check12_1_11
    · exact check12_1_12
    · exact check12_1_13
    · exact check12_1_14
    · exact check12_1_15
    · exact check12_1_16
  · rcases (by omega : y=3 ∨ y=4 ∨ y=5 ∨ y=6 ∨ y=7 ∨ y=8 ∨ y=9 ∨ y=10 ∨ y=11 ∨ y=12 ∨ y=13 ∨ y=14 ∨ y=15 ∨ y=16) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact check12_2_3
    · exact check12_2_4
    · exact check12_2_5
    · exact check12_2_6
    · exact check12_2_7
    · exact check12_2_8
    · exact check12_2_9
    · exact check12_2_10
    · exact check12_2_11
    · exact check12_2_12
    · exact check12_2_13
    · exact check12_2_14
    · exact check12_2_15
    · exact check12_2_16
  · rcases (by omega : y=4 ∨ y=5 ∨ y=6 ∨ y=7 ∨ y=8 ∨ y=9 ∨ y=10 ∨ y=11 ∨ y=12 ∨ y=13 ∨ y=14 ∨ y=15 ∨ y=16) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact check12_3_4
    · exact check12_3_5
    · exact check12_3_6
    · exact check12_3_7
    · exact check12_3_8
    · exact check12_3_9
    · exact check12_3_10
    · exact check12_3_11
    · exact check12_3_12
    · exact check12_3_13
    · exact check12_3_14
    · exact check12_3_15
    · exact check12_3_16
  · rcases (by omega : y=5 ∨ y=6 ∨ y=7 ∨ y=8 ∨ y=9 ∨ y=10 ∨ y=11 ∨ y=12 ∨ y=13 ∨ y=14 ∨ y=15 ∨ y=16) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact check12_4_5
    · exact check12_4_6
    · exact check12_4_7
    · exact check12_4_8
    · exact check12_4_9
    · exact check12_4_10
    · exact check12_4_11
    · exact check12_4_12
    · exact check12_4_13
    · exact check12_4_14
    · exact check12_4_15
    · exact check12_4_16
  · rcases (by omega : y=6 ∨ y=7 ∨ y=8 ∨ y=9 ∨ y=10 ∨ y=11 ∨ y=12 ∨ y=13 ∨ y=14 ∨ y=15 ∨ y=16) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact check12_5_6
    · exact check12_5_7
    · exact check12_5_8
    · exact check12_5_9
    · exact check12_5_10
    · exact check12_5_11
    · exact check12_5_12
    · exact check12_5_13
    · exact check12_5_14
    · exact check12_5_15
    · exact check12_5_16

theorem before13 : Before 13 := before12.extend short12

end Rudin
