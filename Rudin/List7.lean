/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Row5_1_2_10
public import Rudin.Row5_1_2_11
public import Rudin.Row5_1_2_13
public import Rudin.Row5_1_2_14
public import Rudin.Row5_1_2_16
public import Rudin.Row5_1_2_4
public import Rudin.Row5_1_2_5
public import Rudin.Row5_1_2_6
public import Rudin.Row5_1_2_9
public import Rudin.Row5_1_3_11
public import Rudin.Row5_1_3_13
public import Rudin.Row5_1_3_16
public import Rudin.Row5_1_3_5
public import Rudin.Row5_1_3_7
public import Rudin.Row5_1_3_8
public import Rudin.Row5_1_4_12
public import Rudin.Row5_1_4_15
public import Rudin.Row5_1_4_17
public import Rudin.Row5_1_4_6
public import Rudin.Row5_1_4_7
public import Rudin.Row5_1_5_10
public import Rudin.Row5_1_5_11
public import Rudin.Row5_1_5_14
public import Rudin.Row5_1_6_17
public import Rudin.Row5_1_6_8
public import Rudin.Row5_2_3_10
public import Rudin.Row5_2_3_11
public import Rudin.Row5_2_3_12
public import Rudin.Row5_2_3_13
public import Rudin.Row5_2_3_6
public import Rudin.Row5_2_3_7
public import Rudin.Row5_2_3_8
public import Rudin.Row5_2_5_11
public import Rudin.Row5_2_5_13
public import Rudin.Row5_2_7_10
public import Rudin.Row5_2_7_11
public import Rudin.Row5_2_7_14
public import Rudin.Row5_3_4_17
public import Rudin.Row5_3_7_12
public import Rudin.Row5_4_5_10
public import Rudin.Row5_4_5_11
public import Rudin.Row5_4_7_12
public import Rudin.Row5_5_10_17

@[expose] public section


namespace Rudin.Elliptic.Tables

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def list7 : List Row := [
  ⟨5,10,17⟩,
  ⟨2,3,12⟩,
  ⟨1,2,10⟩,
  ⟨1,6,17⟩,
  ⟨2,7,14⟩,
  ⟨1,5,14⟩,
  ⟨2,3,11⟩,
  ⟨1,2,5⟩,
  ⟨4,5,11⟩,
  ⟨2,8,12⟩,
  ⟨2,3,7⟩,
  ⟨3,7,12⟩,
  ⟨1,3,16⟩,
  ⟨2,7,10⟩,
  ⟨1,2,16⟩,
  ⟨1,4,12⟩,
  ⟨2,4,12⟩,
  ⟨2,3,10⟩,
  ⟨4,7,12⟩,
  ⟨1,5,11⟩,
  ⟨1,4,17⟩,
  ⟨1,3,7⟩,
  ⟨4,5,10⟩,
  ⟨1,2,9⟩,
  ⟨2,5,13⟩,
  ⟨3,4,17⟩,
  ⟨2,3,8⟩,
  ⟨1,6,8⟩,
  ⟨1,4,15⟩,
  ⟨1,3,13⟩,
  ⟨2,7,11⟩,
  ⟨2,3,13⟩,
  ⟨2,4,10⟩,
  ⟨1,5,10⟩,
  ⟨2,6,10⟩,
  ⟨2,5,11⟩,
  ⟨4,6,12⟩,
  ⟨1,3,11⟩,
  ⟨1,2,14⟩,
  ⟨1,4,7⟩,
  ⟨1,4,6⟩,
  ⟨3,6,15⟩,
  ⟨1,2,11⟩,
  ⟨1,3,5⟩,
  ⟨3,6,12⟩,
  ⟨1,3,8⟩,
  ⟨1,2,13⟩,
  ⟨2,4,8⟩]

theorem checked7 : Row.Checked 7 22 list7 := by
  apply Row.cons (Row.restrict row5_10_17x1_5 (by decide) (by decide))
  apply Row.cons (Row.restrict row2_3_12x1_5 (by decide) (by decide))
  apply Row.cons (Row.restrict row1_2_10x1_5 (by decide) (by decide))
  apply Row.cons (Row.restrict row1_6_17x1_5 (by decide) (by decide))
  apply Row.cons (Row.restrict row2_7_14x1_5 (by decide) (by decide))
  apply Row.cons (Row.restrict row1_5_14x1_5 (by decide) (by decide))
  apply Row.cons (Row.restrict row2_3_11x1_5 (by decide) (by decide))
  apply Row.cons (Row.restrict row1_2_5x1_5 (by decide) (by decide))
  apply Row.cons (Row.restrict row4_5_11x1_5 (by decide) (by decide))
  apply Row.cons (Row.restrict row1_4_6x2_5 (by decide) (by decide))
  apply Row.cons (Row.restrict row2_3_7x1_5 (by decide) (by decide))
  apply Row.cons (Row.restrict row3_7_12x1_5 (by decide) (by decide))
  apply Row.cons (Row.restrict row1_3_16x1_5 (by decide) (by decide))
  apply Row.cons (Row.restrict row2_7_10x1_5 (by decide) (by decide))
  apply Row.cons (Row.restrict row1_2_16x1_5 (by decide) (by decide))
  apply Row.cons (Row.restrict row1_4_12x1_5 (by decide) (by decide))
  apply Row.cons (Row.restrict row1_2_6x2_5 (by decide) (by decide))
  apply Row.cons (Row.restrict row2_3_10x1_5 (by decide) (by decide))
  apply Row.cons (Row.restrict row4_7_12x1_5 (by decide) (by decide))
  apply Row.cons (Row.restrict row1_5_11x1_5 (by decide) (by decide))
  apply Row.cons (Row.restrict row1_4_17x1_5 (by decide) (by decide))
  apply Row.cons (Row.restrict row1_3_7x1_5 (by decide) (by decide))
  apply Row.cons (Row.restrict row4_5_10x1_5 (by decide) (by decide))
  apply Row.cons (Row.restrict row1_2_9x1_5 (by decide) (by decide))
  apply Row.cons (Row.restrict row2_5_13x1_5 (by decide) (by decide))
  apply Row.cons (Row.restrict row3_4_17x1_5 (by decide) (by decide))
  apply Row.cons (Row.restrict row2_3_8x1_5 (by decide) (by decide))
  apply Row.cons (Row.restrict row1_6_8x1_5 (by decide) (by decide))
  apply Row.cons (Row.restrict row1_4_15x1_5 (by decide) (by decide))
  apply Row.cons (Row.restrict row1_3_13x1_5 (by decide) (by decide))
  apply Row.cons (Row.restrict row2_7_11x1_5 (by decide) (by decide))
  apply Row.cons (Row.restrict row2_3_13x1_5 (by decide) (by decide))
  apply Row.cons (Row.restrict row1_2_5x2_5 (by decide) (by decide))
  apply Row.cons (Row.restrict row1_5_10x1_5 (by decide) (by decide))
  apply Row.cons (Row.restrict row1_3_5x2_5 (by decide) (by decide))
  apply Row.cons (Row.restrict row2_5_11x1_5 (by decide) (by decide))
  apply Row.cons (Row.restrict row2_3_6x2_5 (by decide) (by decide))
  apply Row.cons (Row.restrict row1_3_11x1_5 (by decide) (by decide))
  apply Row.cons (Row.restrict row1_2_14x1_5 (by decide) (by decide))
  apply Row.cons (Row.restrict row1_4_7x1_5 (by decide) (by decide))
  apply Row.cons (Row.restrict row1_4_6x1_5 (by decide) (by decide))
  apply Row.cons (Row.restrict row1_2_5x3_5 (by decide) (by decide))
  apply Row.cons (Row.restrict row1_2_11x1_5 (by decide) (by decide))
  apply Row.cons (Row.restrict row1_3_5x1_5 (by decide) (by decide))
  apply Row.cons (Row.restrict row1_2_4x3_5 (by decide) (by decide))
  apply Row.cons (Row.restrict row1_3_8x1_5 (by decide) (by decide))
  apply Row.cons (Row.restrict row1_2_13x1_5 (by decide) (by decide))
  apply Row.cons (Row.restrict row1_2_4x2_5 (by decide) (by decide))
  exact Row.nil

end Rudin.Elliptic.Tables
