/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Hot

@[expose] public section


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c9_10_21 : Pattern := ⟨9,10,21,by decide,by decide,by decide⟩

theorem ready9_10_21 : c9_10_21.Ready 43 :=
  c9_10_21.prepare (d:=210) (g:=1) (j:=2) (L:=3) (mods:=[5, 9, 8, 7, 16])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row9_10_21x1 : Row.Valid 11 51 ⟨9,10,21⟩ :=
  Row.certifyTrial (d:=1) ready9_10_21 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB

namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c8_9_28 : Pattern := ⟨8,9,28,by decide,by decide,by decide⟩

theorem ready8_9_28 : c8_9_28.Ready 36 :=
  c8_9_28.prepare (d:=7) (g:=6) (j:=2) (L:=3) (mods:=[3, 7, 8, 5, 32])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row8_9_28x1 : Row.Valid 11 51 ⟨8,9,28⟩ :=
  Row.certifyTrial (d:=1) ready8_9_28 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB

namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c8_9_26 : Pattern := ⟨8,9,26,by decide,by decide,by decide⟩

theorem ready8_9_26 : c8_9_26.Ready 46 :=
  c8_9_26.prepare (d:=26) (g:=3) (j:=2) (L:=3) (mods:=[3, 8, 16])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row8_9_26x1 : Row.Valid 11 51 ⟨8,9,26⟩ :=
  Row.certifyTrial (d:=1) ready8_9_26 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB

namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c8_9_25 : Pattern := ⟨8,9,25,by decide,by decide,by decide⟩

theorem ready8_9_25 : c8_9_25.Ready 58 :=
  c8_9_25.prepare (d:=1) (g:=15) (j:=2) (L:=3) (mods:=[8, 5, 17])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row8_9_25x1 : Row.Valid 11 51 ⟨8,9,25⟩ :=
  Row.certifyTrial (d:=1) ready8_9_25 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB
