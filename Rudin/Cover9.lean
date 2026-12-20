/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Cover8
public import Rudin.List9
public import Rudin.Part9_00
public import Rudin.Part9_01
public import Rudin.Part9_02

@[expose] public section


namespace Rudin
open Elliptic Elliptic.Tables

set_option maxHeartbeats 16000000
set_option maxRecDepth 16384

theorem rows9 : Row.Extension.mask (list9 ++ corners9) = bits9 := by decide +kernel

theorem short9 : ShortExclusion 9 := by
  apply Row.Extension.by_branches (Row.Extension.checkedAppend checked9 symm9) (by decide) before9 (by decide) rows9
  intro x y hx hx' hy hy'
  rw [show Row.tip 9 1 = 8 by decide] at hx'
  rw [show Row.tip 9 2 = 12 by decide] at hy'
  rcases (by omega : x=1 ∨ x=2 ∨ x=3 ∨ x=4 ∨ x=5 ∨ x=6 ∨ x=7 ∨ x=8) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rcases (by omega : y=2 ∨ y=3 ∨ y=4 ∨ y=5 ∨ y=6 ∨ y=7 ∨ y=8 ∨ y=9 ∨ y=10 ∨ y=11 ∨ y=12) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact check9_1_2
    · exact check9_1_3
    · exact check9_1_4
    · exact check9_1_5
    · exact check9_1_6
    · exact check9_1_7
    · exact check9_1_8
    · exact check9_1_9
    · exact check9_1_10
    · exact check9_1_11
    · exact check9_1_12
  · rcases (by omega : y=3 ∨ y=4 ∨ y=5 ∨ y=6 ∨ y=7 ∨ y=8 ∨ y=9 ∨ y=10 ∨ y=11 ∨ y=12) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact check9_2_3
    · exact check9_2_4
    · exact check9_2_5
    · exact check9_2_6
    · exact check9_2_7
    · exact check9_2_8
    · exact check9_2_9
    · exact check9_2_10
    · exact check9_2_11
    · exact check9_2_12
  · rcases (by omega : y=4 ∨ y=5 ∨ y=6 ∨ y=7 ∨ y=8 ∨ y=9 ∨ y=10 ∨ y=11 ∨ y=12) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact check9_3_4
    · exact check9_3_5
    · exact check9_3_6
    · exact check9_3_7
    · exact check9_3_8
    · exact check9_3_9
    · exact check9_3_10
    · exact check9_3_11
    · exact check9_3_12
  · rcases (by omega : y=5 ∨ y=6 ∨ y=7 ∨ y=8 ∨ y=9 ∨ y=10 ∨ y=11 ∨ y=12) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact check9_4_5
    · exact check9_4_6
    · exact check9_4_7
    · exact check9_4_8
    · exact check9_4_9
    · exact check9_4_10
    · exact check9_4_11
    · exact check9_4_12
  · rcases (by omega : y=6 ∨ y=7 ∨ y=8 ∨ y=9 ∨ y=10 ∨ y=11 ∨ y=12) with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact check9_5_6
    · exact check9_5_7
    · exact check9_5_8
    · exact check9_5_9
    · exact check9_5_10
    · exact check9_5_11
    · exact check9_5_12
  · rcases (by omega : y=7 ∨ y=8 ∨ y=9 ∨ y=10 ∨ y=11 ∨ y=12) with rfl|rfl|rfl|rfl|rfl|rfl
    · exact check9_6_7
    · exact check9_6_8
    · exact check9_6_9
    · exact check9_6_10
    · exact check9_6_11
    · exact check9_6_12
  · rcases (by omega : y=8 ∨ y=9 ∨ y=10 ∨ y=11 ∨ y=12) with rfl|rfl|rfl|rfl|rfl
    · exact check9_7_8
    · exact check9_7_9
    · exact check9_7_10
    · exact check9_7_11
    · exact check9_7_12
  · rcases (by omega : y=9 ∨ y=10 ∨ y=11 ∨ y=12) with rfl|rfl|rfl|rfl
    · exact check9_8_9
    · exact check9_8_10
    · exact check9_8_11
    · exact check9_8_12

theorem before10 : Before 10 := before9.extend short9

end Rudin
