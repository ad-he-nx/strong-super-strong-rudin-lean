/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Twelve

@[expose] public section


namespace Rudin.Elliptic.Tables.PC
open PA

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem row1_3_16x1 : Row.Valid 12 57 ⟨1,3,16⟩ :=
  Row.certifyTrial (d:=1) ready1_3_16 (by decide +kernel) (by decide) (by decide)

theorem row1_3_18x1 : Row.Valid 12 57 ⟨1,3,18⟩ :=
  Row.certifyTrial (d:=1) ready1_3_18 (by decide +kernel) (by decide) (by decide)

theorem row1_3_19x1 : Row.Valid 12 57 ⟨1,3,19⟩ :=
  Row.certifyTrial (d:=1) ready1_3_19 (by decide +kernel) (by decide) (by decide)

theorem row1_3_22x1 : Row.Valid 12 57 ⟨1,3,22⟩ :=
  Row.certifyTrial (d:=1) ready1_3_22 (by decide +kernel) (by decide) (by decide)

theorem row1_3_5x1 : Row.Valid 12 57 ⟨1,3,5⟩ :=
  Row.certifyTrial (d:=1) ready1_3_5 (by decide +kernel) (by decide) (by decide)

theorem row1_3_5x2 : Row.Valid 12 57 ⟨2,6,10⟩ :=
  Row.certifyTrial (d:=2) ready1_3_5 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PC

namespace Rudin.Elliptic.Tables.PC
open PA

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem row1_3_5x3 : Row.Valid 12 57 ⟨3,9,15⟩ :=
  Row.certifyTrial (d:=3) ready1_3_5 (by decide +kernel) (by decide) (by decide)

theorem row1_3_5x4 : Row.Valid 12 57 ⟨4,12,20⟩ :=
  Row.certifyTrial (d:=4) ready1_3_5 (by decide +kernel) (by decide) (by decide)

theorem row1_3_7x1 : Row.Valid 12 57 ⟨1,3,7⟩ :=
  Row.certifyTrial (d:=1) ready1_3_7 (by decide +kernel) (by decide) (by decide)

theorem row1_3_7x2 : Row.Valid 12 57 ⟨2,6,14⟩ :=
  Row.certifyTrial (d:=2) ready1_3_7 (by decide +kernel) (by decide) (by decide)

theorem row1_3_7x3 : Row.Valid 12 57 ⟨3,9,21⟩ :=
  Row.certifyTrial (d:=3) ready1_3_7 (by decide +kernel) (by decide) (by decide)

theorem row1_3_8x1 : Row.Valid 12 57 ⟨1,3,8⟩ :=
  Row.certifyTrial (d:=1) ready1_3_8 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PC

namespace Rudin.Elliptic.Tables.PC
open PA

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem row1_3_8x2 : Row.Valid 12 57 ⟨2,6,16⟩ :=
  Row.certifyTrial (d:=2) ready1_3_8 (by decide +kernel) (by decide) (by decide)

theorem row1_3_9x1 : Row.Valid 12 57 ⟨1,3,9⟩ :=
  Row.certifyTrial (d:=1) ready1_3_9 (by decide +kernel) (by decide) (by decide)

theorem row1_3_9x2 : Row.Valid 12 57 ⟨2,6,18⟩ :=
  Row.certifyTrial (d:=2) ready1_3_9 (by decide +kernel) (by decide) (by decide)

theorem row1_4_10x1 : Row.Valid 12 57 ⟨1,4,10⟩ :=
  Row.certifyTrial (d:=1) ready1_4_10 (by decide +kernel) (by decide) (by decide)

theorem row1_4_10x2 : Row.Valid 12 57 ⟨2,8,20⟩ :=
  Row.certifyTrial (d:=2) ready1_4_10 (by decide +kernel) (by decide) (by decide)

theorem row1_4_12x1 : Row.Valid 12 57 ⟨1,4,12⟩ :=
  Row.certifyTrial (d:=1) ready1_4_12 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PC

namespace Rudin.Elliptic.Tables.PC
open PA

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem row1_4_13x1 : Row.Valid 12 57 ⟨1,4,13⟩ :=
  Row.certifyTrial (d:=1) ready1_4_13 (by decide +kernel) (by decide) (by decide)

theorem row1_4_15x1 : Row.Valid 12 57 ⟨1,4,15⟩ :=
  Row.certifyTrial (d:=1) ready1_4_15 (by decide +kernel) (by decide) (by decide)

theorem row1_4_17x1 : Row.Valid 12 57 ⟨1,4,17⟩ :=
  Row.certifyTrial (d:=1) ready1_4_17 (by decide +kernel) (by decide) (by decide)

theorem row1_4_19x1 : Row.Valid 12 57 ⟨1,4,19⟩ :=
  Row.certifyTrial (d:=1) ready1_4_19 (by decide +kernel) (by decide) (by decide)

theorem row1_4_20x1 : Row.Valid 12 57 ⟨1,4,20⟩ :=
  Row.certifyTrial (d:=1) ready1_4_20 (by decide +kernel) (by decide) (by decide)

theorem row1_4_21x1 : Row.Valid 12 57 ⟨1,4,21⟩ :=
  Row.certifyTrial (d:=1) ready1_4_21 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PC

namespace Rudin.Elliptic.Tables.PC
open PA

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem row1_4_22x1 : Row.Valid 12 57 ⟨1,4,22⟩ :=
  Row.certifyTrial (d:=1) ready1_4_22 (by decide +kernel) (by decide) (by decide)

theorem row1_4_6x1 : Row.Valid 12 57 ⟨1,4,6⟩ :=
  Row.certifyTrial (d:=1) ready1_4_6 (by decide +kernel) (by decide) (by decide)

theorem row1_4_6x2 : Row.Valid 12 57 ⟨2,8,12⟩ :=
  Row.certifyTrial (d:=2) ready1_4_6 (by decide +kernel) (by decide) (by decide)

theorem row1_4_6x3 : Row.Valid 12 57 ⟨3,12,18⟩ :=
  Row.certifyTrial (d:=3) ready1_4_6 (by decide +kernel) (by decide) (by decide)

theorem row1_4_7x1 : Row.Valid 12 57 ⟨1,4,7⟩ :=
  Row.certifyTrial (d:=1) ready1_4_7 (by decide +kernel) (by decide) (by decide)

theorem row1_4_7x2 : Row.Valid 12 57 ⟨2,8,14⟩ :=
  Row.certifyTrial (d:=2) ready1_4_7 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PC

namespace Rudin.Elliptic.Tables.PC
open PA

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem row1_4_7x3 : Row.Valid 12 57 ⟨3,12,21⟩ :=
  Row.certifyTrial (d:=3) ready1_4_7 (by decide +kernel) (by decide) (by decide)

theorem row1_4_8x1 : Row.Valid 12 57 ⟨1,4,8⟩ :=
  Row.certifyTrial (d:=1) ready1_4_8 (by decide +kernel) (by decide) (by decide)

theorem row1_4_8x2 : Row.Valid 12 57 ⟨2,8,16⟩ :=
  Row.certifyTrial (d:=2) ready1_4_8 (by decide +kernel) (by decide) (by decide)

theorem row1_5_10x1 : Row.Valid 12 57 ⟨1,5,10⟩ :=
  Row.certifyTrial (d:=1) ready1_5_10 (by decide +kernel) (by decide) (by decide)

theorem row1_5_10x2 : Row.Valid 12 57 ⟨2,10,20⟩ :=
  Row.certifyTrial (d:=2) ready1_5_10 (by decide +kernel) (by decide) (by decide)

theorem row1_5_11x1 : Row.Valid 12 57 ⟨1,5,11⟩ :=
  Row.certifyTrial (d:=1) ready1_5_11 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PC
