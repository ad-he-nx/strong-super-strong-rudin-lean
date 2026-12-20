/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Twelve

@[expose] public section


namespace Rudin.Elliptic.Tables.PC
open PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem row3_5_28x1 : Row.Valid 12 57 ⟨3,5,28⟩ :=
  Row.certifyTrial (d:=1) ready3_5_28 (by decide +kernel) (by decide) (by decide)

theorem row3_5_9x3 : Row.Valid 12 57 ⟨9,15,27⟩ :=
  Row.certifyTrial (d:=3) ready3_5_9 (by decide +kernel) (by decide) (by decide)

theorem row3_6_13x2 : Row.Valid 12 57 ⟨6,12,26⟩ :=
  Row.certifyTrial (d:=2) ready3_6_13 (by decide +kernel) (by decide) (by decide)

theorem row3_6_14x2 : Row.Valid 12 57 ⟨6,12,28⟩ :=
  Row.certifyTrial (d:=2) ready3_6_14 (by decide +kernel) (by decide) (by decide)

theorem row3_6_23x1 : Row.Valid 12 57 ⟨3,6,23⟩ :=
  Row.certifyTrial (d:=1) ready3_6_23 (by decide +kernel) (by decide) (by decide)

theorem row3_6_25x1 : Row.Valid 12 57 ⟨3,6,25⟩ :=
  Row.certifyTrial (d:=1) ready3_6_25 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PC

namespace Rudin.Elliptic.Tables.PC
open PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem row3_7_12x2 : Row.Valid 12 57 ⟨6,14,24⟩ :=
  Row.certifyTrial (d:=2) ready3_7_12 (by decide +kernel) (by decide) (by decide)

theorem row3_7_13x2 : Row.Valid 12 57 ⟨6,14,26⟩ :=
  Row.certifyTrial (d:=2) ready3_7_13 (by decide +kernel) (by decide) (by decide)

theorem row3_7_23x1 : Row.Valid 12 57 ⟨3,7,23⟩ :=
  Row.certifyTrial (d:=1) ready3_7_23 (by decide +kernel) (by decide) (by decide)

theorem row3_7_26x1 : Row.Valid 12 57 ⟨3,7,26⟩ :=
  Row.certifyTrial (d:=1) ready3_7_26 (by decide +kernel) (by decide) (by decide)

theorem row3_7_27x1 : Row.Valid 12 57 ⟨3,7,27⟩ :=
  Row.certifyTrial (d:=1) ready3_7_27 (by decide +kernel) (by decide) (by decide)

theorem row3_7_28x1 : Row.Valid 12 57 ⟨3,7,28⟩ :=
  Row.certifyTrial (d:=1) ready3_7_28 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PC

namespace Rudin.Elliptic.Tables.PC
open PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem row3_8_12x2 : Row.Valid 12 57 ⟨6,16,24⟩ :=
  Row.certifyTrial (d:=2) ready3_8_12 (by decide +kernel) (by decide) (by decide)

theorem row3_8_26x1 : Row.Valid 12 57 ⟨3,8,26⟩ :=
  Row.certifyTrial (d:=1) ready3_8_26 (by decide +kernel) (by decide) (by decide)

theorem row3_8_27x1 : Row.Valid 12 57 ⟨3,8,27⟩ :=
  Row.certifyTrial (d:=1) ready3_8_27 (by decide +kernel) (by decide) (by decide)

theorem row3_8_28x1 : Row.Valid 12 57 ⟨3,8,28⟩ :=
  Row.certifyTrial (d:=1) ready3_8_28 (by decide +kernel) (by decide) (by decide)

theorem row3_9_13x2 : Row.Valid 12 57 ⟨6,18,26⟩ :=
  Row.certifyTrial (d:=2) ready3_9_13 (by decide +kernel) (by decide) (by decide)

theorem row3_9_14x2 : Row.Valid 12 57 ⟨6,18,28⟩ :=
  Row.certifyTrial (d:=2) ready3_9_14 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PC

namespace Rudin.Elliptic.Tables.PC
open PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem row3_9_20x1 : Row.Valid 12 57 ⟨3,9,20⟩ :=
  Row.certifyTrial (d:=1) ready3_9_20 (by decide +kernel) (by decide) (by decide)

theorem row3_9_22x1 : Row.Valid 12 57 ⟨3,9,22⟩ :=
  Row.certifyTrial (d:=1) ready3_9_22 (by decide +kernel) (by decide) (by decide)

theorem row3_9_28x1 : Row.Valid 12 57 ⟨3,9,28⟩ :=
  Row.certifyTrial (d:=1) ready3_9_28 (by decide +kernel) (by decide) (by decide)

theorem row3_9_29x1 : Row.Valid 12 57 ⟨3,9,29⟩ :=
  Row.certifyTrial (d:=1) ready3_9_29 (by decide +kernel) (by decide) (by decide)

theorem row4_10_19x1 : Row.Valid 12 57 ⟨4,10,19⟩ :=
  Row.certifyTrial (d:=1) ready4_10_19 (by decide +kernel) (by decide) (by decide)

theorem row4_10_25x1 : Row.Valid 12 57 ⟨4,10,25⟩ :=
  Row.certifyTrial (d:=1) ready4_10_25 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PC

namespace Rudin.Elliptic.Tables.PC
open PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem row4_10_27x1 : Row.Valid 12 57 ⟨4,10,27⟩ :=
  Row.certifyTrial (d:=1) ready4_10_27 (by decide +kernel) (by decide) (by decide)

theorem row4_11_16x1 : Row.Valid 12 57 ⟨4,11,16⟩ :=
  Row.certifyTrial (d:=1) ready4_11_16 (by decide +kernel) (by decide) (by decide)

theorem row4_11_20x1 : Row.Valid 12 57 ⟨4,11,20⟩ :=
  Row.certifyTrial (d:=1) ready4_11_20 (by decide +kernel) (by decide) (by decide)

theorem row4_11_23x1 : Row.Valid 12 57 ⟨4,11,23⟩ :=
  Row.certifyTrial (d:=1) ready4_11_23 (by decide +kernel) (by decide) (by decide)

theorem row4_12_17x1 : Row.Valid 12 57 ⟨4,12,17⟩ :=
  Row.certifyTrial (d:=1) ready4_12_17 (by decide +kernel) (by decide) (by decide)

theorem row4_12_19x1 : Row.Valid 12 57 ⟨4,12,19⟩ :=
  Row.certifyTrial (d:=1) ready4_12_19 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PC

namespace Rudin.Elliptic.Tables.PC
open PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem row4_12_21x1 : Row.Valid 12 57 ⟨4,12,21⟩ :=
  Row.certifyTrial (d:=1) ready4_12_21 (by decide +kernel) (by decide) (by decide)

theorem row4_12_23x1 : Row.Valid 12 57 ⟨4,12,23⟩ :=
  Row.certifyTrial (d:=1) ready4_12_23 (by decide +kernel) (by decide) (by decide)

theorem row4_13_19x1 : Row.Valid 12 57 ⟨4,13,19⟩ :=
  Row.certifyTrial (d:=1) ready4_13_19 (by decide +kernel) (by decide) (by decide)

theorem row4_13_20x1 : Row.Valid 12 57 ⟨4,13,20⟩ :=
  Row.certifyTrial (d:=1) ready4_13_20 (by decide +kernel) (by decide) (by decide)

theorem row4_13_21x1 : Row.Valid 12 57 ⟨4,13,21⟩ :=
  Row.certifyTrial (d:=1) ready4_13_21 (by decide +kernel) (by decide) (by decide)

theorem row4_15_22x1 : Row.Valid 12 57 ⟨4,15,22⟩ :=
  Row.certifyTrial (d:=1) ready4_15_22 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PC
