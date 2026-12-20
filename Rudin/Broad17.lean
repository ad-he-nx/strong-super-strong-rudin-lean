/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Twelve

@[expose] public section


namespace Rudin.Elliptic.Tables.PC
open PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem row8_9_24x1 : Row.Valid 12 57 ⟨8,9,24⟩ :=
  Row.certifyTrial (d:=1) ready8_9_24 (by decide +kernel) (by decide) (by decide)

theorem row8_9_25x1 : Row.Valid 12 57 ⟨8,9,25⟩ :=
  Row.certifyTrial (d:=1) ready8_9_25 (by decide +kernel) (by decide) (by decide)

theorem row8_9_26x1 : Row.Valid 12 57 ⟨8,9,26⟩ :=
  Row.certifyTrial (d:=1) ready8_9_26 (by decide +kernel) (by decide) (by decide)

theorem row8_9_28x1 : Row.Valid 12 57 ⟨8,9,28⟩ :=
  Row.certifyTrial (d:=1) ready8_9_28 (by decide +kernel) (by decide) (by decide)

theorem row9_10_21x1 : Row.Valid 12 57 ⟨9,10,21⟩ :=
  Row.certifyTrial (d:=1) ready9_10_21 (by decide +kernel) (by decide) (by decide)

theorem row9_10_22x1 : Row.Valid 12 57 ⟨9,10,22⟩ :=
  Row.certifyTrial (d:=1) ready9_10_22 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PC

namespace Rudin.Elliptic.Tables.PC
open PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem row9_10_23x1 : Row.Valid 12 57 ⟨9,10,23⟩ :=
  Row.certifyTrial (d:=1) ready9_10_23 (by decide +kernel) (by decide) (by decide)

theorem row9_10_24x1 : Row.Valid 12 57 ⟨9,10,24⟩ :=
  Row.certifyTrial (d:=1) ready9_10_24 (by decide +kernel) (by decide) (by decide)

theorem row9_10_25x1 : Row.Valid 12 57 ⟨9,10,25⟩ :=
  Row.certifyTrial (d:=1) ready9_10_25 (by decide +kernel) (by decide) (by decide)

theorem row9_11_23x1 : Row.Valid 12 57 ⟨9,11,23⟩ :=
  Row.certifyTrial (d:=1) ready9_11_23 (by decide +kernel) (by decide) (by decide)

theorem row9_11_25x1 : Row.Valid 12 57 ⟨9,11,25⟩ :=
  Row.certifyTrial (d:=1) ready9_11_25 (by decide +kernel) (by decide) (by decide)

theorem row9_12_22x1 : Row.Valid 12 57 ⟨9,12,22⟩ :=
  Row.certifyTrial (d:=1) ready9_12_22 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PC

namespace Rudin.Elliptic.Tables.PC
open PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem row9_12_23x1 : Row.Valid 12 57 ⟨9,12,23⟩ :=
  Row.certifyTrial (d:=1) ready9_12_23 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PC
