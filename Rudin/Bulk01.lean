/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Hot

@[expose] public section


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c9_10_25 : Pattern := ⟨9,10,25,by decide,by decide,by decide⟩

theorem ready9_10_25 : c9_10_25.Ready 50 :=
  c9_10_25.prepare (d:=10) (g:=5) (j:=2) (L:=3) (mods:=[3, 8, 16])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row9_10_25x1 : Row.Valid 11 51 ⟨9,10,25⟩ :=
  Row.certifyTrial (d:=1) ready9_10_25 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB

namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c9_10_24 : Pattern := ⟨9,10,24,by decide,by decide,by decide⟩

theorem ready9_10_24 : c9_10_24.Ready 43 :=
  c9_10_24.prepare (d:=15) (g:=4) (j:=2) (L:=3) (mods:=[5, 8, 9, 16])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row9_10_24x1 : Row.Valid 11 51 ⟨9,10,24⟩ :=
  Row.certifyTrial (d:=1) ready9_10_24 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB

namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c9_10_23 : Pattern := ⟨9,10,23,by decide,by decide,by decide⟩

theorem ready9_10_23 : c9_10_23.Ready 46 :=
  c9_10_23.prepare (d:=230) (g:=1) (j:=2) (L:=3) (mods:=[3, 8, 5, 13, 16, 7, 23])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row9_10_23x1 : Row.Valid 11 51 ⟨9,10,23⟩ :=
  Row.certifyTrial (d:=1) ready9_10_23 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB

namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c9_10_22 : Pattern := ⟨9,10,22,by decide,by decide,by decide⟩

theorem ready9_10_22 : c9_10_22.Ready 43 :=
  c9_10_22.prepare (d:=55) (g:=2) (j:=2) (L:=3) (mods:=[3, 8, 5, 16, 11])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row9_10_22x1 : Row.Valid 11 51 ⟨9,10,22⟩ :=
  Row.certifyTrial (d:=1) ready9_10_22 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB
