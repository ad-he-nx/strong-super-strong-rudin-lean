/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Twelve

@[expose] public section


namespace Rudin.Elliptic.Tables.PC
open PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem row1_5_25x1 : Row.Valid 12 57 ⟨1,5,25⟩ :=
  Row.certifyTrial (d:=1) ready1_5_25 (by decide +kernel) (by decide) (by decide)

theorem row1_5_27x1 : Row.Valid 12 57 ⟨1,5,27⟩ :=
  Row.certifyTrial (d:=1) ready1_5_27 (by decide +kernel) (by decide) (by decide)

theorem row1_5_28x1 : Row.Valid 12 57 ⟨1,5,28⟩ :=
  Row.certifyTrial (d:=1) ready1_5_28 (by decide +kernel) (by decide) (by decide)

theorem row1_5_29x1 : Row.Valid 12 57 ⟨1,5,29⟩ :=
  Row.certifyTrial (d:=1) ready1_5_29 (by decide +kernel) (by decide) (by decide)

theorem row1_5_9x3 : Row.Valid 12 57 ⟨3,15,27⟩ :=
  Row.certifyTrial (d:=3) ready1_5_9 (by decide +kernel) (by decide) (by decide)

theorem row1_6_12x2 : Row.Valid 12 57 ⟨2,12,24⟩ :=
  Row.certifyTrial (d:=2) ready1_6_12 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PC

namespace Rudin.Elliptic.Tables.PC
open PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem row1_6_26x1 : Row.Valid 12 57 ⟨1,6,26⟩ :=
  Row.certifyTrial (d:=1) ready1_6_26 (by decide +kernel) (by decide) (by decide)

theorem row1_6_27x1 : Row.Valid 12 57 ⟨1,6,27⟩ :=
  Row.certifyTrial (d:=1) ready1_6_27 (by decide +kernel) (by decide) (by decide)

theorem row1_6_29x1 : Row.Valid 12 57 ⟨1,6,29⟩ :=
  Row.certifyTrial (d:=1) ready1_6_29 (by decide +kernel) (by decide) (by decide)

theorem row1_6_8x3 : Row.Valid 12 57 ⟨3,18,24⟩ :=
  Row.certifyTrial (d:=3) ready1_6_8 (by decide +kernel) (by decide) (by decide)

theorem row1_6_9x3 : Row.Valid 12 57 ⟨3,18,27⟩ :=
  Row.certifyTrial (d:=3) ready1_6_9 (by decide +kernel) (by decide) (by decide)

theorem row1_7_23x1 : Row.Valid 12 57 ⟨1,7,23⟩ :=
  Row.certifyTrial (d:=1) ready1_7_23 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PC

namespace Rudin.Elliptic.Tables.PC
open PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem row1_7_25x1 : Row.Valid 12 57 ⟨1,7,25⟩ :=
  Row.certifyTrial (d:=1) ready1_7_25 (by decide +kernel) (by decide) (by decide)

theorem row1_7_28x1 : Row.Valid 12 57 ⟨1,7,28⟩ :=
  Row.certifyTrial (d:=1) ready1_7_28 (by decide +kernel) (by decide) (by decide)

theorem row1_7_9x3 : Row.Valid 12 57 ⟨3,21,27⟩ :=
  Row.certifyTrial (d:=3) ready1_7_9 (by decide +kernel) (by decide) (by decide)

theorem row1_8_12x2 : Row.Valid 12 57 ⟨2,16,24⟩ :=
  Row.certifyTrial (d:=2) ready1_8_12 (by decide +kernel) (by decide) (by decide)

theorem row1_8_23x1 : Row.Valid 12 57 ⟨1,8,23⟩ :=
  Row.certifyTrial (d:=1) ready1_8_23 (by decide +kernel) (by decide) (by decide)

theorem row1_8_25x1 : Row.Valid 12 57 ⟨1,8,25⟩ :=
  Row.certifyTrial (d:=1) ready1_8_25 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PC

namespace Rudin.Elliptic.Tables.PC
open PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem row1_8_27x1 : Row.Valid 12 57 ⟨1,8,27⟩ :=
  Row.certifyTrial (d:=1) ready1_8_27 (by decide +kernel) (by decide) (by decide)

theorem row1_8_28x1 : Row.Valid 12 57 ⟨1,8,28⟩ :=
  Row.certifyTrial (d:=1) ready1_8_28 (by decide +kernel) (by decide) (by decide)

theorem row1_9_13x2 : Row.Valid 12 57 ⟨2,18,26⟩ :=
  Row.certifyTrial (d:=2) ready1_9_13 (by decide +kernel) (by decide) (by decide)

theorem row1_9_14x2 : Row.Valid 12 57 ⟨2,18,28⟩ :=
  Row.certifyTrial (d:=2) ready1_9_14 (by decide +kernel) (by decide) (by decide)

theorem row1_9_20x1 : Row.Valid 12 57 ⟨1,9,20⟩ :=
  Row.certifyTrial (d:=1) ready1_9_20 (by decide +kernel) (by decide) (by decide)

theorem row1_9_21x1 : Row.Valid 12 57 ⟨1,9,21⟩ :=
  Row.certifyTrial (d:=1) ready1_9_21 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PC

namespace Rudin.Elliptic.Tables.PC
open PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem row1_9_24x1 : Row.Valid 12 57 ⟨1,9,24⟩ :=
  Row.certifyTrial (d:=1) ready1_9_24 (by decide +kernel) (by decide) (by decide)

theorem row1_9_29x1 : Row.Valid 12 57 ⟨1,9,29⟩ :=
  Row.certifyTrial (d:=1) ready1_9_29 (by decide +kernel) (by decide) (by decide)

theorem row2_10_23x1 : Row.Valid 12 57 ⟨2,10,23⟩ :=
  Row.certifyTrial (d:=1) ready2_10_23 (by decide +kernel) (by decide) (by decide)

theorem row2_10_27x1 : Row.Valid 12 57 ⟨2,10,27⟩ :=
  Row.certifyTrial (d:=1) ready2_10_27 (by decide +kernel) (by decide) (by decide)

theorem row2_11_14x2 : Row.Valid 12 57 ⟨4,22,28⟩ :=
  Row.certifyTrial (d:=2) ready2_11_14 (by decide +kernel) (by decide) (by decide)

theorem row2_11_16x1 : Row.Valid 12 57 ⟨2,11,16⟩ :=
  Row.certifyTrial (d:=1) ready2_11_16 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PC

namespace Rudin.Elliptic.Tables.PC
open PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem row2_11_18x1 : Row.Valid 12 57 ⟨2,11,18⟩ :=
  Row.certifyTrial (d:=1) ready2_11_18 (by decide +kernel) (by decide) (by decide)

theorem row2_11_22x1 : Row.Valid 12 57 ⟨2,11,22⟩ :=
  Row.certifyTrial (d:=1) ready2_11_22 (by decide +kernel) (by decide) (by decide)

theorem row2_12_17x1 : Row.Valid 12 57 ⟨2,12,17⟩ :=
  Row.certifyTrial (d:=1) ready2_12_17 (by decide +kernel) (by decide) (by decide)

theorem row2_12_19x1 : Row.Valid 12 57 ⟨2,12,19⟩ :=
  Row.certifyTrial (d:=1) ready2_12_19 (by decide +kernel) (by decide) (by decide)

theorem row2_12_21x1 : Row.Valid 12 57 ⟨2,12,21⟩ :=
  Row.certifyTrial (d:=1) ready2_12_21 (by decide +kernel) (by decide) (by decide)

theorem row2_12_23x1 : Row.Valid 12 57 ⟨2,12,23⟩ :=
  Row.certifyTrial (d:=1) ready2_12_23 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PC
