/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Twelve

@[expose] public section


namespace Rudin.Elliptic.Tables.PC
open PA

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem row1_9_17x1 : Row.Valid 12 57 ⟨1,9,17⟩ :=
  Row.certifyTrial (d:=1) ready1_9_17 (by decide +kernel) (by decide) (by decide)

theorem row1_9_18x1 : Row.Valid 12 57 ⟨1,9,18⟩ :=
  Row.certifyTrial (d:=1) ready1_9_18 (by decide +kernel) (by decide) (by decide)

theorem row2_10_15x1 : Row.Valid 12 57 ⟨2,10,15⟩ :=
  Row.certifyTrial (d:=1) ready2_10_15 (by decide +kernel) (by decide) (by decide)

theorem row2_11_14x1 : Row.Valid 12 57 ⟨2,11,14⟩ :=
  Row.certifyTrial (d:=1) ready2_11_14 (by decide +kernel) (by decide) (by decide)

theorem row2_3_10x1 : Row.Valid 12 57 ⟨2,3,10⟩ :=
  Row.certifyTrial (d:=1) ready2_3_10 (by decide +kernel) (by decide) (by decide)

theorem row2_3_10x2 : Row.Valid 12 57 ⟨4,6,20⟩ :=
  Row.certifyTrial (d:=2) ready2_3_10 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PC

namespace Rudin.Elliptic.Tables.PC
open PA

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem row2_3_11x1 : Row.Valid 12 57 ⟨2,3,11⟩ :=
  Row.certifyTrial (d:=1) ready2_3_11 (by decide +kernel) (by decide) (by decide)

theorem row2_3_11x2 : Row.Valid 12 57 ⟨4,6,22⟩ :=
  Row.certifyTrial (d:=2) ready2_3_11 (by decide +kernel) (by decide) (by decide)

theorem row2_3_12x1 : Row.Valid 12 57 ⟨2,3,12⟩ :=
  Row.certifyTrial (d:=1) ready2_3_12 (by decide +kernel) (by decide) (by decide)

theorem row2_3_13x1 : Row.Valid 12 57 ⟨2,3,13⟩ :=
  Row.certifyTrial (d:=1) ready2_3_13 (by decide +kernel) (by decide) (by decide)

theorem row2_3_14x1 : Row.Valid 12 57 ⟨2,3,14⟩ :=
  Row.certifyTrial (d:=1) ready2_3_14 (by decide +kernel) (by decide) (by decide)

theorem row2_3_15x1 : Row.Valid 12 57 ⟨2,3,15⟩ :=
  Row.certifyTrial (d:=1) ready2_3_15 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PC

namespace Rudin.Elliptic.Tables.PC
open PA

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem row2_3_16x1 : Row.Valid 12 57 ⟨2,3,16⟩ :=
  Row.certifyTrial (d:=1) ready2_3_16 (by decide +kernel) (by decide) (by decide)

theorem row2_3_17x1 : Row.Valid 12 57 ⟨2,3,17⟩ :=
  Row.certifyTrial (d:=1) ready2_3_17 (by decide +kernel) (by decide) (by decide)

theorem row2_3_20x1 : Row.Valid 12 57 ⟨2,3,20⟩ :=
  Row.certifyTrial (d:=1) ready2_3_20 (by decide +kernel) (by decide) (by decide)

theorem row2_3_6x1 : Row.Valid 12 57 ⟨2,3,6⟩ :=
  Row.certifyTrial (d:=1) ready2_3_6 (by decide +kernel) (by decide) (by decide)

theorem row2_3_6x2 : Row.Valid 12 57 ⟨4,6,12⟩ :=
  Row.certifyTrial (d:=2) ready2_3_6 (by decide +kernel) (by decide) (by decide)

theorem row2_3_6x3 : Row.Valid 12 57 ⟨6,9,18⟩ :=
  Row.certifyTrial (d:=3) ready2_3_6 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PC

namespace Rudin.Elliptic.Tables.PC
open PA

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem row2_3_7x1 : Row.Valid 12 57 ⟨2,3,7⟩ :=
  Row.certifyTrial (d:=1) ready2_3_7 (by decide +kernel) (by decide) (by decide)

theorem row2_3_7x2 : Row.Valid 12 57 ⟨4,6,14⟩ :=
  Row.certifyTrial (d:=2) ready2_3_7 (by decide +kernel) (by decide) (by decide)

theorem row2_3_7x3 : Row.Valid 12 57 ⟨6,9,21⟩ :=
  Row.certifyTrial (d:=3) ready2_3_7 (by decide +kernel) (by decide) (by decide)

theorem row2_3_8x1 : Row.Valid 12 57 ⟨2,3,8⟩ :=
  Row.certifyTrial (d:=1) ready2_3_8 (by decide +kernel) (by decide) (by decide)

theorem row2_3_8x2 : Row.Valid 12 57 ⟨4,6,16⟩ :=
  Row.certifyTrial (d:=2) ready2_3_8 (by decide +kernel) (by decide) (by decide)

theorem row2_3_9x1 : Row.Valid 12 57 ⟨2,3,9⟩ :=
  Row.certifyTrial (d:=1) ready2_3_9 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PC

namespace Rudin.Elliptic.Tables.PC
open PA

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem row2_3_9x2 : Row.Valid 12 57 ⟨4,6,18⟩ :=
  Row.certifyTrial (d:=2) ready2_3_9 (by decide +kernel) (by decide) (by decide)

theorem row2_4_13x1 : Row.Valid 12 57 ⟨2,4,13⟩ :=
  Row.certifyTrial (d:=1) ready2_4_13 (by decide +kernel) (by decide) (by decide)

theorem row2_4_17x1 : Row.Valid 12 57 ⟨2,4,17⟩ :=
  Row.certifyTrial (d:=1) ready2_4_17 (by decide +kernel) (by decide) (by decide)

theorem row2_4_21x1 : Row.Valid 12 57 ⟨2,4,21⟩ :=
  Row.certifyTrial (d:=1) ready2_4_21 (by decide +kernel) (by decide) (by decide)

theorem row2_4_7x1 : Row.Valid 12 57 ⟨2,4,7⟩ :=
  Row.certifyTrial (d:=1) ready2_4_7 (by decide +kernel) (by decide) (by decide)

theorem row2_4_7x2 : Row.Valid 12 57 ⟨4,8,14⟩ :=
  Row.certifyTrial (d:=2) ready2_4_7 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PC

namespace Rudin.Elliptic.Tables.PC
open PA

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem row2_4_7x3 : Row.Valid 12 57 ⟨6,12,21⟩ :=
  Row.certifyTrial (d:=3) ready2_4_7 (by decide +kernel) (by decide) (by decide)

theorem row2_4_9x1 : Row.Valid 12 57 ⟨2,4,9⟩ :=
  Row.certifyTrial (d:=1) ready2_4_9 (by decide +kernel) (by decide) (by decide)

theorem row2_4_9x2 : Row.Valid 12 57 ⟨4,8,18⟩ :=
  Row.certifyTrial (d:=2) ready2_4_9 (by decide +kernel) (by decide) (by decide)

theorem row2_5_10x1 : Row.Valid 12 57 ⟨2,5,10⟩ :=
  Row.certifyTrial (d:=1) ready2_5_10 (by decide +kernel) (by decide) (by decide)

theorem row2_5_10x2 : Row.Valid 12 57 ⟨4,10,20⟩ :=
  Row.certifyTrial (d:=2) ready2_5_10 (by decide +kernel) (by decide) (by decide)

theorem row2_5_11x1 : Row.Valid 12 57 ⟨2,5,11⟩ :=
  Row.certifyTrial (d:=1) ready2_5_11 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PC
