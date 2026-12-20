/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Row5_1_2_13
public import Rudin.Row5_1_2_14
public import Rudin.Row5_1_2_4
public import Rudin.Row5_1_2_5
public import Rudin.Row5_1_3_5
public import Rudin.Row5_1_3_8
public import Rudin.Row5_1_4_6
public import Rudin.Row5_1_4_7
public import Rudin.Row5_2_4_7

@[expose] public section


namespace Rudin.Elliptic.Tables

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def list6 : List Row := [
  ⟨1,4,6⟩,
  ⟨1,2,14⟩,
  ⟨1,3,5⟩,
  ⟨3,6,15⟩,
  ⟨1,2,13⟩,
  ⟨2,4,7⟩,
  ⟨1,3,8⟩,
  ⟨1,4,7⟩,
  ⟨2,4,8⟩]

theorem checked6 : Row.Checked 6 15 list6 := by
  apply Row.cons (Row.restrict row1_4_6x1_5 (by decide) (by decide))
  apply Row.cons (Row.restrict row1_2_14x1_5 (by decide) (by decide))
  apply Row.cons (Row.restrict row1_3_5x1_5 (by decide) (by decide))
  apply Row.cons (Row.restrict row1_2_5x3_5 (by decide) (by decide))
  apply Row.cons (Row.restrict row1_2_13x1_5 (by decide) (by decide))
  apply Row.cons (Row.restrict row2_4_7x1_5 (by decide) (by decide))
  apply Row.cons (Row.restrict row1_3_8x1_5 (by decide) (by decide))
  apply Row.cons (Row.restrict row1_4_7x1_5 (by decide) (by decide))
  apply Row.cons (Row.restrict row1_2_4x2_5 (by decide) (by decide))
  exact Row.nil

end Rudin.Elliptic.Tables
