/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.FastParent

@[expose] public section


namespace Rudin.Elliptic.Tables

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c1_2_9 : Pattern := ⟨1,2,9,by decide,by decide,by decide⟩

theorem ready1_2_9 : c1_2_9.Ready 55 :=
  c1_2_9.fastReady_sound (d:=2) (g:=3) (j:=2) (L:=3) (mods:=[3, 7])
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem row1_2_9x1_5 : Row.Valid 7 26 ⟨1,2,9⟩ :=
  Row.certify (d:=1) ready1_2_9 (by decide +kernel) (by decide) (by decide)


end Rudin.Elliptic.Tables
