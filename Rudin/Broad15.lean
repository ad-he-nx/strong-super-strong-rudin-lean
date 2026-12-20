/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Twelve

@[expose] public section


namespace Rudin.Elliptic.Tables.PC
open PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem row5_12_20x1 : Row.Valid 12 57 ⟨5,12,20⟩ :=
  Row.certifyTrial (d:=1) ready5_12_20 (by decide +kernel) (by decide) (by decide)

theorem row5_13_19x1 : Row.Valid 12 57 ⟨5,13,19⟩ :=
  Row.certifyTrial (d:=1) ready5_13_19 (by decide +kernel) (by decide) (by decide)

theorem row5_14_22x1 : Row.Valid 12 57 ⟨5,14,22⟩ :=
  Row.certifyTrial (d:=1) ready5_14_22 (by decide +kernel) (by decide) (by decide)

theorem row5_6_12x2 : Row.Valid 12 57 ⟨10,12,24⟩ :=
  Row.certifyTrial (d:=2) ready5_6_12 (by decide +kernel) (by decide) (by decide)

theorem row5_6_13x2 : Row.Valid 12 57 ⟨10,12,26⟩ :=
  Row.certifyTrial (d:=2) ready5_6_13 (by decide +kernel) (by decide) (by decide)

theorem row5_6_14x2 : Row.Valid 12 57 ⟨10,12,28⟩ :=
  Row.certifyTrial (d:=2) ready5_6_14 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PC

namespace Rudin.Elliptic.Tables.PC
open PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem row5_6_21x1 : Row.Valid 12 57 ⟨5,6,21⟩ :=
  Row.certifyTrial (d:=1) ready5_6_21 (by decide +kernel) (by decide) (by decide)

theorem row5_6_23x1 : Row.Valid 12 57 ⟨5,6,23⟩ :=
  Row.certifyTrial (d:=1) ready5_6_23 (by decide +kernel) (by decide) (by decide)

theorem row5_6_26x1 : Row.Valid 12 57 ⟨5,6,26⟩ :=
  Row.certifyTrial (d:=1) ready5_6_26 (by decide +kernel) (by decide) (by decide)

theorem row5_6_27x1 : Row.Valid 12 57 ⟨5,6,27⟩ :=
  Row.certifyTrial (d:=1) ready5_6_27 (by decide +kernel) (by decide) (by decide)

theorem row5_6_28x1 : Row.Valid 12 57 ⟨5,6,28⟩ :=
  Row.certifyTrial (d:=1) ready5_6_28 (by decide +kernel) (by decide) (by decide)

theorem row5_7_13x2 : Row.Valid 12 57 ⟨10,14,26⟩ :=
  Row.certifyTrial (d:=2) ready5_7_13 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PC

namespace Rudin.Elliptic.Tables.PC
open PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem row5_7_27x1 : Row.Valid 12 57 ⟨5,7,27⟩ :=
  Row.certifyTrial (d:=1) ready5_7_27 (by decide +kernel) (by decide) (by decide)

theorem row5_8_14x2 : Row.Valid 12 57 ⟨10,16,28⟩ :=
  Row.certifyTrial (d:=2) ready5_8_14 (by decide +kernel) (by decide) (by decide)

theorem row5_8_24x1 : Row.Valid 12 57 ⟨5,8,24⟩ :=
  Row.certifyTrial (d:=1) ready5_8_24 (by decide +kernel) (by decide) (by decide)

theorem row5_8_29x1 : Row.Valid 12 57 ⟨5,8,29⟩ :=
  Row.certifyTrial (d:=1) ready5_8_29 (by decide +kernel) (by decide) (by decide)

theorem row5_9_19x1 : Row.Valid 12 57 ⟨5,9,19⟩ :=
  Row.certifyTrial (d:=1) ready5_9_19 (by decide +kernel) (by decide) (by decide)

theorem row5_9_21x1 : Row.Valid 12 57 ⟨5,9,21⟩ :=
  Row.certifyTrial (d:=1) ready5_9_21 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PC

namespace Rudin.Elliptic.Tables.PC
open PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem row5_9_22x1 : Row.Valid 12 57 ⟨5,9,22⟩ :=
  Row.certifyTrial (d:=1) ready5_9_22 (by decide +kernel) (by decide) (by decide)

theorem row5_9_23x1 : Row.Valid 12 57 ⟨5,9,23⟩ :=
  Row.certifyTrial (d:=1) ready5_9_23 (by decide +kernel) (by decide) (by decide)

theorem row5_9_28x1 : Row.Valid 12 57 ⟨5,9,28⟩ :=
  Row.certifyTrial (d:=1) ready5_9_28 (by decide +kernel) (by decide) (by decide)

theorem row6_10_17x1 : Row.Valid 12 57 ⟨6,10,17⟩ :=
  Row.certifyTrial (d:=1) ready6_10_17 (by decide +kernel) (by decide) (by decide)

theorem row6_10_19x1 : Row.Valid 12 57 ⟨6,10,19⟩ :=
  Row.certifyTrial (d:=1) ready6_10_19 (by decide +kernel) (by decide) (by decide)

theorem row6_10_27x1 : Row.Valid 12 57 ⟨6,10,27⟩ :=
  Row.certifyTrial (d:=1) ready6_10_27 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PC

namespace Rudin.Elliptic.Tables.PC
open PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem row6_11_19x1 : Row.Valid 12 57 ⟨6,11,19⟩ :=
  Row.certifyTrial (d:=1) ready6_11_19 (by decide +kernel) (by decide) (by decide)

theorem row6_11_22x1 : Row.Valid 12 57 ⟨6,11,22⟩ :=
  Row.certifyTrial (d:=1) ready6_11_22 (by decide +kernel) (by decide) (by decide)

theorem row6_11_23x1 : Row.Valid 12 57 ⟨6,11,23⟩ :=
  Row.certifyTrial (d:=1) ready6_11_23 (by decide +kernel) (by decide) (by decide)

theorem row6_13_21x1 : Row.Valid 12 57 ⟨6,13,21⟩ :=
  Row.certifyTrial (d:=1) ready6_13_21 (by decide +kernel) (by decide) (by decide)

theorem row6_7_24x1 : Row.Valid 12 57 ⟨6,7,24⟩ :=
  Row.certifyTrial (d:=1) ready6_7_24 (by decide +kernel) (by decide) (by decide)

theorem row6_7_25x1 : Row.Valid 12 57 ⟨6,7,25⟩ :=
  Row.certifyTrial (d:=1) ready6_7_25 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PC

namespace Rudin.Elliptic.Tables.PC
open PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem row6_7_26x1 : Row.Valid 12 57 ⟨6,7,26⟩ :=
  Row.certifyTrial (d:=1) ready6_7_26 (by decide +kernel) (by decide) (by decide)

theorem row6_7_27x1 : Row.Valid 12 57 ⟨6,7,27⟩ :=
  Row.certifyTrial (d:=1) ready6_7_27 (by decide +kernel) (by decide) (by decide)

theorem row6_7_29x1 : Row.Valid 12 57 ⟨6,7,29⟩ :=
  Row.certifyTrial (d:=1) ready6_7_29 (by decide +kernel) (by decide) (by decide)

theorem row6_9_20x1 : Row.Valid 12 57 ⟨6,9,20⟩ :=
  Row.certifyTrial (d:=1) ready6_9_20 (by decide +kernel) (by decide) (by decide)

theorem row6_9_23x1 : Row.Valid 12 57 ⟨6,9,23⟩ :=
  Row.certifyTrial (d:=1) ready6_9_23 (by decide +kernel) (by decide) (by decide)

theorem row6_9_25x1 : Row.Valid 12 57 ⟨6,9,25⟩ :=
  Row.certifyTrial (d:=1) ready6_9_25 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PC
