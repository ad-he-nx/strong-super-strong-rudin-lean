/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Twelve

@[expose] public section


namespace Rudin.Elliptic.Tables.PC
open PA

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem row1_10_12x1 : Row.Valid 12 57 ⟨1,10,12⟩ :=
  Row.certifyTrial (d:=1) ready1_10_12 (by decide +kernel) (by decide) (by decide)

theorem row1_10_13x1 : Row.Valid 12 57 ⟨1,10,13⟩ :=
  Row.certifyTrial (d:=1) ready1_10_13 (by decide +kernel) (by decide) (by decide)

theorem row1_10_16x1 : Row.Valid 12 57 ⟨1,10,16⟩ :=
  Row.certifyTrial (d:=1) ready1_10_16 (by decide +kernel) (by decide) (by decide)

theorem row1_11_14x1 : Row.Valid 12 57 ⟨1,11,14⟩ :=
  Row.certifyTrial (d:=1) ready1_11_14 (by decide +kernel) (by decide) (by decide)

theorem row1_11_15x1 : Row.Valid 12 57 ⟨1,11,15⟩ :=
  Row.certifyTrial (d:=1) ready1_11_15 (by decide +kernel) (by decide) (by decide)

theorem row1_2_10x1 : Row.Valid 12 57 ⟨1,2,10⟩ :=
  Row.certifyTrial (d:=1) ready1_2_10 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PC

namespace Rudin.Elliptic.Tables.PC
open PA

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem row1_2_10x2 : Row.Valid 12 57 ⟨2,4,20⟩ :=
  Row.certifyTrial (d:=2) ready1_2_10 (by decide +kernel) (by decide) (by decide)

theorem row1_2_11x1 : Row.Valid 12 57 ⟨1,2,11⟩ :=
  Row.certifyTrial (d:=1) ready1_2_11 (by decide +kernel) (by decide) (by decide)

theorem row1_2_11x2 : Row.Valid 12 57 ⟨2,4,22⟩ :=
  Row.certifyTrial (d:=2) ready1_2_11 (by decide +kernel) (by decide) (by decide)

theorem row1_2_13x1 : Row.Valid 12 57 ⟨1,2,13⟩ :=
  Row.certifyTrial (d:=1) ready1_2_13 (by decide +kernel) (by decide) (by decide)

theorem row1_2_14x1 : Row.Valid 12 57 ⟨1,2,14⟩ :=
  Row.certifyTrial (d:=1) ready1_2_14 (by decide +kernel) (by decide) (by decide)

theorem row1_2_16x1 : Row.Valid 12 57 ⟨1,2,16⟩ :=
  Row.certifyTrial (d:=1) ready1_2_16 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PC

namespace Rudin.Elliptic.Tables.PC
open PA

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem row1_2_17x1 : Row.Valid 12 57 ⟨1,2,17⟩ :=
  Row.certifyTrial (d:=1) ready1_2_17 (by decide +kernel) (by decide) (by decide)

theorem row1_2_19x1 : Row.Valid 12 57 ⟨1,2,19⟩ :=
  Row.certifyTrial (d:=1) ready1_2_19 (by decide +kernel) (by decide) (by decide)

theorem row1_2_20x1 : Row.Valid 12 57 ⟨1,2,20⟩ :=
  Row.certifyTrial (d:=1) ready1_2_20 (by decide +kernel) (by decide) (by decide)

theorem row1_2_21x1 : Row.Valid 12 57 ⟨1,2,21⟩ :=
  Row.certifyTrial (d:=1) ready1_2_21 (by decide +kernel) (by decide) (by decide)

theorem row1_2_4x1 : Row.Valid 12 57 ⟨1,2,4⟩ :=
  Row.certifyTrial (d:=1) ready1_2_4 (by decide +kernel) (by decide) (by decide)

theorem row1_2_4x2 : Row.Valid 12 57 ⟨2,4,8⟩ :=
  Row.certifyTrial (d:=2) ready1_2_4 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PC

namespace Rudin.Elliptic.Tables.PC
open PA

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem row1_2_4x3 : Row.Valid 12 57 ⟨3,6,12⟩ :=
  Row.certifyTrial (d:=3) ready1_2_4 (by decide +kernel) (by decide) (by decide)

theorem row1_2_4x4 : Row.Valid 12 57 ⟨4,8,16⟩ :=
  Row.certifyTrial (d:=4) ready1_2_4 (by decide +kernel) (by decide) (by decide)

theorem row1_2_4x5 : Row.Valid 12 57 ⟨5,10,20⟩ :=
  Row.certifyTrial (d:=5) ready1_2_4 (by decide +kernel) (by decide) (by decide)

theorem row1_2_5x1 : Row.Valid 12 57 ⟨1,2,5⟩ :=
  Row.certifyTrial (d:=1) ready1_2_5 (by decide +kernel) (by decide) (by decide)

theorem row1_2_5x2 : Row.Valid 12 57 ⟨2,4,10⟩ :=
  Row.certifyTrial (d:=2) ready1_2_5 (by decide +kernel) (by decide) (by decide)

theorem row1_2_5x3 : Row.Valid 12 57 ⟨3,6,15⟩ :=
  Row.certifyTrial (d:=3) ready1_2_5 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PC

namespace Rudin.Elliptic.Tables.PC
open PA

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem row1_2_5x4 : Row.Valid 12 57 ⟨4,8,20⟩ :=
  Row.certifyTrial (d:=4) ready1_2_5 (by decide +kernel) (by decide) (by decide)

theorem row1_2_6x1 : Row.Valid 12 57 ⟨1,2,6⟩ :=
  Row.certifyTrial (d:=1) ready1_2_6 (by decide +kernel) (by decide) (by decide)

theorem row1_2_6x2 : Row.Valid 12 57 ⟨2,4,12⟩ :=
  Row.certifyTrial (d:=2) ready1_2_6 (by decide +kernel) (by decide) (by decide)

theorem row1_2_6x3 : Row.Valid 12 57 ⟨3,6,18⟩ :=
  Row.certifyTrial (d:=3) ready1_2_6 (by decide +kernel) (by decide) (by decide)

theorem row1_2_8x1 : Row.Valid 12 57 ⟨1,2,8⟩ :=
  Row.certifyTrial (d:=1) ready1_2_8 (by decide +kernel) (by decide) (by decide)

theorem row1_2_8x2 : Row.Valid 12 57 ⟨2,4,16⟩ :=
  Row.certifyTrial (d:=2) ready1_2_8 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PC

namespace Rudin.Elliptic.Tables.PC
open PA

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem row1_2_9x1 : Row.Valid 12 57 ⟨1,2,9⟩ :=
  Row.certifyTrial (d:=1) ready1_2_9 (by decide +kernel) (by decide) (by decide)

theorem row1_2_9x2 : Row.Valid 12 57 ⟨2,4,18⟩ :=
  Row.certifyTrial (d:=2) ready1_2_9 (by decide +kernel) (by decide) (by decide)

theorem row1_3_11x1 : Row.Valid 12 57 ⟨1,3,11⟩ :=
  Row.certifyTrial (d:=1) ready1_3_11 (by decide +kernel) (by decide) (by decide)

theorem row1_3_11x2 : Row.Valid 12 57 ⟨2,6,22⟩ :=
  Row.certifyTrial (d:=2) ready1_3_11 (by decide +kernel) (by decide) (by decide)

theorem row1_3_12x1 : Row.Valid 12 57 ⟨1,3,12⟩ :=
  Row.certifyTrial (d:=1) ready1_3_12 (by decide +kernel) (by decide) (by decide)

theorem row1_3_13x1 : Row.Valid 12 57 ⟨1,3,13⟩ :=
  Row.certifyTrial (d:=1) ready1_3_13 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PC
