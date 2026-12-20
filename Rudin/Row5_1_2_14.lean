/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.FastParent

@[expose] public section


namespace Rudin.Elliptic.Tables

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c1_2_14 : Pattern := ⟨1,2,14,by decide,by decide,by decide⟩

theorem ready1_2_14 : c1_2_14.Ready 40 :=
  c1_2_14.fastReady_sound (d:=7) (g:=2) (j:=2) (L:=3) (mods:=[8, 7, 9])
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem row1_2_14x1_5 : Row.Valid 6 26 ⟨1,2,14⟩ :=
  Row.certify (d:=1) ready1_2_14 (by decide +kernel) (by decide) (by decide)


end Rudin.Elliptic.Tables
