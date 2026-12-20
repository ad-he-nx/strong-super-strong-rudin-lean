/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.FastParent

@[expose] public section


namespace Rudin.Elliptic.Tables

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c1_3_11 : Pattern := ⟨1,3,11,by decide,by decide,by decide⟩

theorem ready1_3_11 : c1_3_11.Ready 42 :=
  c1_3_11.fastReady_sound (d:=33) (g:=1) (j:=2) (L:=3) (mods:=[8, 3, 9, 16])
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem row1_3_11x1_5 : Row.Valid 5 26 ⟨1,3,11⟩ :=
  Row.certify (d:=1) ready1_3_11 (by decide +kernel) (by decide) (by decide)


end Rudin.Elliptic.Tables
