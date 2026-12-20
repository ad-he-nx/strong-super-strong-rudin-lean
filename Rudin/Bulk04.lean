/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Hot

@[expose] public section


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c8_9_20 : Pattern := ⟨8,9,20,by decide,by decide,by decide⟩

theorem ready8_9_20 : c8_9_20.Ready 43 :=
  c8_9_20.prepare (d:=5) (g:=6) (j:=2) (L:=3) (mods:=[3, 8, 5, 16, 32])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row8_9_20x1 : Row.Valid 11 51 ⟨8,9,20⟩ :=
  Row.certifyTrial (d:=1) ready8_9_20 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB

namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c8_11_24 : Pattern := ⟨8,11,24,by decide,by decide,by decide⟩

theorem ready8_11_24 : c8_11_24.Ready 41 :=
  c8_11_24.prepare (d:=66) (g:=2) (j:=2) (L:=3) (mods:=[3, 11, 32])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row8_11_24x1 : Row.Valid 11 51 ⟨8,11,24⟩ :=
  Row.certifyTrial (d:=1) ready8_11_24 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB

namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c8_11_23 : Pattern := ⟨8,11,23,by decide,by decide,by decide⟩

theorem ready8_11_23 : c8_11_23.Ready 51 :=
  c8_11_23.prepare (d:=253) (g:=1) (j:=2) (L:=3) (mods:=[5, 9, 8])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row8_11_23x1 : Row.Valid 11 51 ⟨8,11,23⟩ :=
  Row.certifyTrial (d:=1) ready8_11_23 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB

namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c8_11_22 : Pattern := ⟨8,11,22,by decide,by decide,by decide⟩

theorem ready8_11_22 : c8_11_22.Ready 37 :=
  c8_11_22.prepare (d:=2) (g:=11) (j:=2) (L:=3) (mods:=[8, 3, 7, 9, 16])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row8_11_22x1 : Row.Valid 11 51 ⟨8,11,22⟩ :=
  Row.certifyTrial (d:=1) ready8_11_22 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB
