/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.FastParent

@[expose] public section


namespace Rudin.Elliptic.Tables

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c2_6_9 : Pattern := ⟨2,6,9,by decide,by decide,by decide⟩

theorem ready2_6_9 : c2_6_9.Ready 46 :=
  c2_6_9.fastReady_sound (d:=6) (g:=3) (j:=2) (L:=3) (mods:=[9, 8, 16])
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem row2_6_9x1_5 : Row.Valid 8 26 ⟨2,6,9⟩ :=
  Row.certify (d:=1) ready2_6_9 (by decide +kernel) (by decide) (by decide)


end Rudin.Elliptic.Tables
