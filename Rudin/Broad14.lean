/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Twelve

@[expose] public section


namespace Rudin.Elliptic.Tables.PC
open PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem row4_5_12x2 : Row.Valid 12 57 ⟨8,10,24⟩ :=
  Row.certifyTrial (d:=2) ready4_5_12 (by decide +kernel) (by decide) (by decide)

theorem row4_5_13x2 : Row.Valid 12 57 ⟨8,10,26⟩ :=
  Row.certifyTrial (d:=2) ready4_5_13 (by decide +kernel) (by decide) (by decide)

theorem row4_5_14x2 : Row.Valid 12 57 ⟨8,10,28⟩ :=
  Row.certifyTrial (d:=2) ready4_5_14 (by decide +kernel) (by decide) (by decide)

theorem row4_5_23x1 : Row.Valid 12 57 ⟨4,5,23⟩ :=
  Row.certifyTrial (d:=1) ready4_5_23 (by decide +kernel) (by decide) (by decide)

theorem row4_5_24x1 : Row.Valid 12 57 ⟨4,5,24⟩ :=
  Row.certifyTrial (d:=1) ready4_5_24 (by decide +kernel) (by decide) (by decide)

theorem row4_5_25x1 : Row.Valid 12 57 ⟨4,5,25⟩ :=
  Row.certifyTrial (d:=1) ready4_5_25 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PC

namespace Rudin.Elliptic.Tables.PC
open PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem row4_5_29x1 : Row.Valid 12 57 ⟨4,5,29⟩ :=
  Row.certifyTrial (d:=1) ready4_5_29 (by decide +kernel) (by decide) (by decide)

theorem row4_6_13x2 : Row.Valid 12 57 ⟨8,12,26⟩ :=
  Row.certifyTrial (d:=2) ready4_6_13 (by decide +kernel) (by decide) (by decide)

theorem row4_6_27x1 : Row.Valid 12 57 ⟨4,6,27⟩ :=
  Row.certifyTrial (d:=1) ready4_6_27 (by decide +kernel) (by decide) (by decide)

theorem row4_7_12x2 : Row.Valid 12 57 ⟨8,14,24⟩ :=
  Row.certifyTrial (d:=2) ready4_7_12 (by decide +kernel) (by decide) (by decide)

theorem row4_7_14x2 : Row.Valid 12 57 ⟨8,14,28⟩ :=
  Row.certifyTrial (d:=2) ready4_7_14 (by decide +kernel) (by decide) (by decide)

theorem row4_7_24x1 : Row.Valid 12 57 ⟨4,7,24⟩ :=
  Row.certifyTrial (d:=1) ready4_7_24 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PC

namespace Rudin.Elliptic.Tables.PC
open PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem row4_7_25x1 : Row.Valid 12 57 ⟨4,7,25⟩ :=
  Row.certifyTrial (d:=1) ready4_7_25 (by decide +kernel) (by decide) (by decide)

theorem row4_7_28x1 : Row.Valid 12 57 ⟨4,7,28⟩ :=
  Row.certifyTrial (d:=1) ready4_7_28 (by decide +kernel) (by decide) (by decide)

theorem row4_7_29x1 : Row.Valid 12 57 ⟨4,7,29⟩ :=
  Row.certifyTrial (d:=1) ready4_7_29 (by decide +kernel) (by decide) (by decide)

theorem row4_8_13x2 : Row.Valid 12 57 ⟨8,16,26⟩ :=
  Row.certifyTrial (d:=2) ready4_8_13 (by decide +kernel) (by decide) (by decide)

theorem row4_8_23x1 : Row.Valid 12 57 ⟨4,8,23⟩ :=
  Row.certifyTrial (d:=1) ready4_8_23 (by decide +kernel) (by decide) (by decide)

theorem row4_8_25x1 : Row.Valid 12 57 ⟨4,8,25⟩ :=
  Row.certifyTrial (d:=1) ready4_8_25 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PC

namespace Rudin.Elliptic.Tables.PC
open PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem row4_8_27x1 : Row.Valid 12 57 ⟨4,8,27⟩ :=
  Row.certifyTrial (d:=1) ready4_8_27 (by decide +kernel) (by decide) (by decide)

theorem row4_8_29x1 : Row.Valid 12 57 ⟨4,8,29⟩ :=
  Row.certifyTrial (d:=1) ready4_8_29 (by decide +kernel) (by decide) (by decide)

theorem row4_9_14x2 : Row.Valid 12 57 ⟨8,18,28⟩ :=
  Row.certifyTrial (d:=2) ready4_9_14 (by decide +kernel) (by decide) (by decide)

theorem row4_9_19x1 : Row.Valid 12 57 ⟨4,9,19⟩ :=
  Row.certifyTrial (d:=1) ready4_9_19 (by decide +kernel) (by decide) (by decide)

theorem row4_9_20x1 : Row.Valid 12 57 ⟨4,9,20⟩ :=
  Row.certifyTrial (d:=1) ready4_9_20 (by decide +kernel) (by decide) (by decide)

theorem row4_9_21x1 : Row.Valid 12 57 ⟨4,9,21⟩ :=
  Row.certifyTrial (d:=1) ready4_9_21 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PC

namespace Rudin.Elliptic.Tables.PC
open PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem row4_9_23x1 : Row.Valid 12 57 ⟨4,9,23⟩ :=
  Row.certifyTrial (d:=1) ready4_9_23 (by decide +kernel) (by decide) (by decide)

theorem row4_9_24x1 : Row.Valid 12 57 ⟨4,9,24⟩ :=
  Row.certifyTrial (d:=1) ready4_9_24 (by decide +kernel) (by decide) (by decide)

theorem row4_9_27x1 : Row.Valid 12 57 ⟨4,9,27⟩ :=
  Row.certifyTrial (d:=1) ready4_9_27 (by decide +kernel) (by decide) (by decide)

theorem row4_9_28x1 : Row.Valid 12 57 ⟨4,9,28⟩ :=
  Row.certifyTrial (d:=1) ready4_9_28 (by decide +kernel) (by decide) (by decide)

theorem row5_10_28x1 : Row.Valid 12 57 ⟨5,10,28⟩ :=
  Row.certifyTrial (d:=1) ready5_10_28 (by decide +kernel) (by decide) (by decide)

theorem row5_11_19x1 : Row.Valid 12 57 ⟨5,11,19⟩ :=
  Row.certifyTrial (d:=1) ready5_11_19 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PC

namespace Rudin.Elliptic.Tables.PC
open PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem row5_11_20x1 : Row.Valid 12 57 ⟨5,11,20⟩ :=
  Row.certifyTrial (d:=1) ready5_11_20 (by decide +kernel) (by decide) (by decide)

theorem row5_11_21x1 : Row.Valid 12 57 ⟨5,11,21⟩ :=
  Row.certifyTrial (d:=1) ready5_11_21 (by decide +kernel) (by decide) (by decide)

theorem row5_11_23x1 : Row.Valid 12 57 ⟨5,11,23⟩ :=
  Row.certifyTrial (d:=1) ready5_11_23 (by decide +kernel) (by decide) (by decide)

theorem row5_11_24x1 : Row.Valid 12 57 ⟨5,11,24⟩ :=
  Row.certifyTrial (d:=1) ready5_11_24 (by decide +kernel) (by decide) (by decide)

theorem row5_11_25x1 : Row.Valid 12 57 ⟨5,11,25⟩ :=
  Row.certifyTrial (d:=1) ready5_11_25 (by decide +kernel) (by decide) (by decide)

theorem row5_12_18x1 : Row.Valid 12 57 ⟨5,12,18⟩ :=
  Row.certifyTrial (d:=1) ready5_12_18 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PC
