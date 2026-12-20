/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.FastParent

@[expose] public section


namespace Rudin.Elliptic.Tables

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c3_4_8 : Pattern := ⟨3,4,8,by decide,by decide,by decide⟩

theorem ready3_4_8 : c3_4_8.Ready 45 :=
  c3_4_8.fastReady_sound (d:=2) (g:=4) (j:=2) (L:=3) (mods:=[3, 8, 9])
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem row3_4_8x1_5 : Row.Valid 8 26 ⟨3,4,8⟩ :=
  Row.certify (d:=1) ready3_4_8 (by decide +kernel) (by decide) (by decide)


end Rudin.Elliptic.Tables
