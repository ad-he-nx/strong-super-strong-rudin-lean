/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Hot

@[expose] public section


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c8_11_21 : Pattern := ⟨8,11,21,by decide,by decide,by decide⟩

theorem ready8_11_21 : c8_11_21.Ready 51 :=
  c8_11_21.prepare (d:=231) (g:=1) (j:=2) (L:=3) (mods:=[3, 7, 8, 11, 16])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row8_11_21x1 : Row.Valid 11 51 ⟨8,11,21⟩ :=
  Row.certifyTrial (d:=1) ready8_11_21 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB

namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c8_11_20 : Pattern := ⟨8,11,20,by decide,by decide,by decide⟩

theorem ready8_11_20 : c8_11_20.Ready 38 :=
  c8_11_20.prepare (d:=55) (g:=2) (j:=2) (L:=3) (mods:=[9, 8, 5, 16, 32, 11])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row8_11_20x1 : Row.Valid 11 51 ⟨8,11,20⟩ :=
  Row.certifyTrial (d:=1) ready8_11_20 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB

namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c8_10_27 : Pattern := ⟨8,10,27,by decide,by decide,by decide⟩

theorem ready8_10_27 : c8_10_27.Ready 36 :=
  c8_10_27.prepare (d:=30) (g:=3) (j:=2) (L:=3) (mods:=[3, 5, 8, 16, 19])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row8_10_27x1 : Row.Valid 11 51 ⟨8,10,27⟩ :=
  Row.certifyTrial (d:=1) ready8_10_27 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB

namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c8_10_23 : Pattern := ⟨8,10,23,by decide,by decide,by decide⟩

theorem ready8_10_23 : c8_10_23.Ready 44 :=
  c8_10_23.prepare (d:=230) (g:=1) (j:=2) (L:=3) (mods:=[5, 8, 3, 9, 16])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row8_10_23x1 : Row.Valid 11 51 ⟨8,10,23⟩ :=
  Row.certifyTrial (d:=1) ready8_10_23 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB
