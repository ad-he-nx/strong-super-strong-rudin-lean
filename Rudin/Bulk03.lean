/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Hot

@[expose] public section


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c8_9_24 : Pattern := ⟨8,9,24,by decide,by decide,by decide⟩

theorem ready8_9_24 : c8_9_24.Ready 36 :=
  c8_9_24.prepare (d:=6) (g:=6) (j:=2) (L:=3) (mods:=[5, 9, 32])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row8_9_24x1 : Row.Valid 11 51 ⟨8,9,24⟩ :=
  Row.certifyTrial (d:=1) ready8_9_24 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB

namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c8_9_23 : Pattern := ⟨8,9,23,by decide,by decide,by decide⟩

theorem ready8_9_23 : c8_9_23.Ready 51 :=
  c8_9_23.prepare (d:=23) (g:=3) (j:=2) (L:=3) (mods:=[3, 7, 5, 8, 23])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row8_9_23x1 : Row.Valid 11 51 ⟨8,9,23⟩ :=
  Row.certifyTrial (d:=1) ready8_9_23 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB

namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c8_9_22 : Pattern := ⟨8,9,22,by decide,by decide,by decide⟩

theorem ready8_9_22 : c8_9_22.Ready 37 :=
  c8_9_22.prepare (d:=22) (g:=3) (j:=2) (L:=3) (mods:=[3, 8, 16, 7, 11, 13])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row8_9_22x1 : Row.Valid 11 51 ⟨8,9,22⟩ :=
  Row.certifyTrial (d:=1) ready8_9_22 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB

namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c8_9_21 : Pattern := ⟨8,9,21,by decide,by decide,by decide⟩

theorem ready8_9_21 : c8_9_21.Ready 52 :=
  c8_9_21.prepare (d:=21) (g:=3) (j:=2) (L:=3) (mods:=[8, 7, 9])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row8_9_21x1 : Row.Valid 11 51 ⟨8,9,21⟩ :=
  Row.certifyTrial (d:=1) ready8_9_21 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB
