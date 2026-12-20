/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Row5_1_2_11
public import Rudin.Row5_1_2_4
public import Rudin.Row5_1_3_11
public import Rudin.Row5_1_3_8
public import Rudin.Row5_1_4_7
public import Rudin.Row5_2_3_6
public import Rudin.Row5_2_4_7
public import Rudin.Row5_2_5_11

@[expose] public section


namespace Rudin.Elliptic.Tables

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def list5 : List Row := [
  ⟨4,6,12⟩,
  ⟨2,4,8⟩,
  ⟨1,4,7⟩,
  ⟨2,5,11⟩,
  ⟨1,3,8⟩,
  ⟨2,4,7⟩,
  ⟨3,6,12⟩,
  ⟨1,2,11⟩,
  ⟨1,3,11⟩]

theorem checked5 : Row.Checked 5 12 list5 := by
  apply Row.cons (Row.restrict row2_3_6x2_5 (by decide) (by decide))
  apply Row.cons (Row.restrict row1_2_4x2_5 (by decide) (by decide))
  apply Row.cons (Row.restrict row1_4_7x1_5 (by decide) (by decide))
  apply Row.cons (Row.restrict row2_5_11x1_5 (by decide) (by decide))
  apply Row.cons (Row.restrict row1_3_8x1_5 (by decide) (by decide))
  apply Row.cons (Row.restrict row2_4_7x1_5 (by decide) (by decide))
  apply Row.cons (Row.restrict row1_2_4x3_5 (by decide) (by decide))
  apply Row.cons (Row.restrict row1_2_11x1_5 (by decide) (by decide))
  apply Row.cons (Row.restrict row1_3_11x1_5 (by decide) (by decide))
  exact Row.nil

end Rudin.Elliptic.Tables
