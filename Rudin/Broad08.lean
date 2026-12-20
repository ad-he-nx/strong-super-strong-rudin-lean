/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Twelve

@[expose] public section


namespace Rudin.Elliptic.Tables.PC
open PA

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem row6_7_22x1 : Row.Valid 12 57 ⟨6,7,22⟩ :=
  Row.certifyTrial (d:=1) ready6_7_22 (by decide +kernel) (by decide) (by decide)

theorem row6_8_15x1 : Row.Valid 12 57 ⟨6,8,15⟩ :=
  Row.certifyTrial (d:=1) ready6_8_15 (by decide +kernel) (by decide) (by decide)

theorem row6_8_17x1 : Row.Valid 12 57 ⟨6,8,17⟩ :=
  Row.certifyTrial (d:=1) ready6_8_17 (by decide +kernel) (by decide) (by decide)

theorem row6_8_19x1 : Row.Valid 12 57 ⟨6,8,19⟩ :=
  Row.certifyTrial (d:=1) ready6_8_19 (by decide +kernel) (by decide) (by decide)

theorem row6_9_16x1 : Row.Valid 12 57 ⟨6,9,16⟩ :=
  Row.certifyTrial (d:=1) ready6_9_16 (by decide +kernel) (by decide) (by decide)

theorem row7_8_16x1 : Row.Valid 12 57 ⟨7,8,16⟩ :=
  Row.certifyTrial (d:=1) ready7_8_16 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PC

namespace Rudin.Elliptic.Tables.PC
open PA

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem row7_8_19x1 : Row.Valid 12 57 ⟨7,8,19⟩ :=
  Row.certifyTrial (d:=1) ready7_8_19 (by decide +kernel) (by decide) (by decide)

theorem row7_9_18x1 : Row.Valid 12 57 ⟨7,9,18⟩ :=
  Row.certifyTrial (d:=1) ready7_9_18 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PC

namespace Rudin.Elliptic.Tables.PC
open PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem row10_11_23x1 : Row.Valid 12 57 ⟨10,11,23⟩ :=
  Row.certifyTrial (d:=1) ready10_11_23 (by decide +kernel) (by decide) (by decide)

theorem row10_11_24x1 : Row.Valid 12 57 ⟨10,11,24⟩ :=
  Row.certifyTrial (d:=1) ready10_11_24 (by decide +kernel) (by decide) (by decide)

theorem row10_11_25x1 : Row.Valid 12 57 ⟨10,11,25⟩ :=
  Row.certifyTrial (d:=1) ready10_11_25 (by decide +kernel) (by decide) (by decide)

theorem row10_12_23x1 : Row.Valid 12 57 ⟨10,12,23⟩ :=
  Row.certifyTrial (d:=1) ready10_12_23 (by decide +kernel) (by decide) (by decide)

theorem row1_10_12x2 : Row.Valid 12 57 ⟨2,20,24⟩ :=
  Row.certifyTrial (d:=2) ready1_10_12 (by decide +kernel) (by decide) (by decide)

theorem row1_10_13x2 : Row.Valid 12 57 ⟨2,20,26⟩ :=
  Row.certifyTrial (d:=2) ready1_10_13 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PC

namespace Rudin.Elliptic.Tables.PC
open PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem row1_10_19x1 : Row.Valid 12 57 ⟨1,10,19⟩ :=
  Row.certifyTrial (d:=1) ready1_10_19 (by decide +kernel) (by decide) (by decide)

theorem row1_10_23x1 : Row.Valid 12 57 ⟨1,10,23⟩ :=
  Row.certifyTrial (d:=1) ready1_10_23 (by decide +kernel) (by decide) (by decide)

theorem row1_10_24x1 : Row.Valid 12 57 ⟨1,10,24⟩ :=
  Row.certifyTrial (d:=1) ready1_10_24 (by decide +kernel) (by decide) (by decide)

theorem row1_10_26x1 : Row.Valid 12 57 ⟨1,10,26⟩ :=
  Row.certifyTrial (d:=1) ready1_10_26 (by decide +kernel) (by decide) (by decide)

theorem row1_11_14x2 : Row.Valid 12 57 ⟨2,22,28⟩ :=
  Row.certifyTrial (d:=2) ready1_11_14 (by decide +kernel) (by decide) (by decide)

theorem row1_11_16x1 : Row.Valid 12 57 ⟨1,11,16⟩ :=
  Row.certifyTrial (d:=1) ready1_11_16 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PC

namespace Rudin.Elliptic.Tables.PC
open PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem row1_11_17x1 : Row.Valid 12 57 ⟨1,11,17⟩ :=
  Row.certifyTrial (d:=1) ready1_11_17 (by decide +kernel) (by decide) (by decide)

theorem row1_11_19x1 : Row.Valid 12 57 ⟨1,11,19⟩ :=
  Row.certifyTrial (d:=1) ready1_11_19 (by decide +kernel) (by decide) (by decide)

theorem row1_11_22x1 : Row.Valid 12 57 ⟨1,11,22⟩ :=
  Row.certifyTrial (d:=1) ready1_11_22 (by decide +kernel) (by decide) (by decide)

theorem row1_11_24x1 : Row.Valid 12 57 ⟨1,11,24⟩ :=
  Row.certifyTrial (d:=1) ready1_11_24 (by decide +kernel) (by decide) (by decide)

theorem row1_12_16x1 : Row.Valid 12 57 ⟨1,12,16⟩ :=
  Row.certifyTrial (d:=1) ready1_12_16 (by decide +kernel) (by decide) (by decide)

theorem row1_12_20x1 : Row.Valid 12 57 ⟨1,12,20⟩ :=
  Row.certifyTrial (d:=1) ready1_12_20 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PC

namespace Rudin.Elliptic.Tables.PC
open PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem row1_12_23x1 : Row.Valid 12 57 ⟨1,12,23⟩ :=
  Row.certifyTrial (d:=1) ready1_12_23 (by decide +kernel) (by decide) (by decide)

theorem row1_13_15x1 : Row.Valid 12 57 ⟨1,13,15⟩ :=
  Row.certifyTrial (d:=1) ready1_13_15 (by decide +kernel) (by decide) (by decide)

theorem row1_13_16x1 : Row.Valid 12 57 ⟨1,13,16⟩ :=
  Row.certifyTrial (d:=1) ready1_13_16 (by decide +kernel) (by decide) (by decide)

theorem row1_13_19x1 : Row.Valid 12 57 ⟨1,13,19⟩ :=
  Row.certifyTrial (d:=1) ready1_13_19 (by decide +kernel) (by decide) (by decide)

theorem row1_13_21x1 : Row.Valid 12 57 ⟨1,13,21⟩ :=
  Row.certifyTrial (d:=1) ready1_13_21 (by decide +kernel) (by decide) (by decide)

theorem row1_14_16x1 : Row.Valid 12 57 ⟨1,14,16⟩ :=
  Row.certifyTrial (d:=1) ready1_14_16 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PC
