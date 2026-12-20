/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Hot

@[expose] public section


set_option Elab.async false

namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c8_10_21 : Pattern := ⟨8,10,21,by decide,by decide,by decide⟩

theorem ready8_10_21 : c8_10_21.Ready 37 :=
  c8_10_21.prepare (d:=210) (g:=1) (j:=2) (L:=3) (mods:=[8, 3, 11, 13, 5, 9, 16])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row8_10_21x1 : Row.Valid 11 51 ⟨8,10,21⟩ :=
  Row.certifyTrial (d:=1) ready8_10_21 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c7_9_28 : Pattern := ⟨7,9,28,by decide,by decide,by decide⟩

theorem ready7_9_28 : c7_9_28.Ready 48 :=
  c7_9_28.prepare (d:=7) (g:=6) (j:=2) (L:=3) (mods:=[3, 8, 16, 32])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row7_9_28x1 : Row.Valid 11 51 ⟨7,9,28⟩ :=
  Row.certifyTrial (d:=1) ready7_9_28 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c7_9_27 : Pattern := ⟨7,9,27,by decide,by decide,by decide⟩

theorem ready7_9_27 : c7_9_27.Ready 36 :=
  c7_9_27.prepare (d:=3) (g:=9) (j:=2) (L:=3) (mods:=[5, 8, 7, 16, 32])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row7_9_27x1 : Row.Valid 11 51 ⟨7,9,27⟩ :=
  Row.certifyTrial (d:=1) ready7_9_27 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c7_9_25 : Pattern := ⟨7,9,25,by decide,by decide,by decide⟩

theorem ready7_9_25 : c7_9_25.Ready 46 :=
  c7_9_25.prepare (d:=1) (g:=15) (j:=2) (L:=3) (mods:=[3, 7, 8])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row7_9_25x1 : Row.Valid 11 51 ⟨7,9,25⟩ :=
  Row.certifyTrial (d:=1) ready7_9_25 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c7_9_24 : Pattern := ⟨7,9,24,by decide,by decide,by decide⟩

theorem ready7_9_24 : c7_9_24.Ready 42 :=
  c7_9_24.prepare (d:=6) (g:=6) (j:=2) (L:=3) (mods:=[9, 8, 5, 7, 16, 17])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row7_9_24x1 : Row.Valid 11 51 ⟨7,9,24⟩ :=
  Row.certifyTrial (d:=1) ready7_9_24 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c7_9_22 : Pattern := ⟨7,9,22,by decide,by decide,by decide⟩

theorem ready7_9_22 : c7_9_22.Ready 60 :=
  c7_9_22.prepare (d:=22) (g:=3) (j:=2) (L:=3) (mods:=[3, 5, 8, 7])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row7_9_22x1 : Row.Valid 11 51 ⟨7,9,22⟩ :=
  Row.certifyTrial (d:=1) ready7_9_22 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c7_9_21 : Pattern := ⟨7,9,21,by decide,by decide,by decide⟩

theorem ready7_9_21 : c7_9_21.Ready 37 :=
  c7_9_21.prepare (d:=21) (g:=3) (j:=2) (L:=3) (mods:=[8, 9, 16, 32])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row7_9_21x1 : Row.Valid 11 51 ⟨7,9,21⟩ :=
  Row.certifyTrial (d:=1) ready7_9_21 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c7_8_28 : Pattern := ⟨7,8,28,by decide,by decide,by decide⟩

theorem ready7_8_28 : c7_8_28.Ready 36 :=
  c7_8_28.prepare (d:=14) (g:=4) (j:=2) (L:=3) (mods:=[3, 8, 5, 9, 32])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row7_8_28x1 : Row.Valid 11 51 ⟨7,8,28⟩ :=
  Row.certifyTrial (d:=1) ready7_8_28 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c7_8_27 : Pattern := ⟨7,8,27,by decide,by decide,by decide⟩

theorem ready7_8_27 : c7_8_27.Ready 48 :=
  c7_8_27.prepare (d:=6) (g:=6) (j:=2) (L:=3) (mods:=[3, 8, 7, 5, 19])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row7_8_27x1 : Row.Valid 11 51 ⟨7,8,27⟩ :=
  Row.certifyTrial (d:=1) ready7_8_27 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c7_8_25 : Pattern := ⟨7,8,25,by decide,by decide,by decide⟩

theorem ready7_8_25 : c7_8_25.Ready 41 :=
  c7_8_25.prepare (d:=2) (g:=10) (j:=2) (L:=3) (mods:=[5, 7, 3, 16])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row7_8_25x1 : Row.Valid 11 51 ⟨7,8,25⟩ :=
  Row.certifyTrial (d:=1) ready7_8_25 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c7_8_23 : Pattern := ⟨7,8,23,by decide,by decide,by decide⟩

theorem ready7_8_23 : c7_8_23.Ready 60 :=
  c7_8_23.prepare (d:=46) (g:=2) (j:=2) (L:=3) (mods:=[8, 3, 9, 5, 23])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row7_8_23x1 : Row.Valid 11 51 ⟨7,8,23⟩ :=
  Row.certifyTrial (d:=1) ready7_8_23 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c7_8_22 : Pattern := ⟨7,8,22,by decide,by decide,by decide⟩

theorem ready7_8_22 : c7_8_22.Ready 46 :=
  c7_8_22.prepare (d:=11) (g:=4) (j:=2) (L:=3) (mods:=[8, 7, 3, 11, 9])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row7_8_22x1 : Row.Valid 11 51 ⟨7,8,22⟩ :=
  Row.certifyTrial (d:=1) ready7_8_22 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c7_13_21 : Pattern := ⟨7,13,21,by decide,by decide,by decide⟩

theorem ready7_13_21 : c7_13_21.Ready 43 :=
  c7_13_21.prepare (d:=273) (g:=1) (j:=2) (L:=3) (mods:=[3, 8, 13, 16])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row7_13_21x1 : Row.Valid 11 51 ⟨7,13,21⟩ :=
  Row.certifyTrial (d:=1) ready7_13_21 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c7_12_21 : Pattern := ⟨7,12,21,by decide,by decide,by decide⟩

theorem ready7_12_21 : c7_12_21.Ready 44 :=
  c7_12_21.prepare (d:=7) (g:=6) (j:=2) (L:=3) (mods:=[9, 8, 5, 32])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row7_12_21x1 : Row.Valid 11 51 ⟨7,12,21⟩ :=
  Row.certifyTrial (d:=1) ready7_12_21 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c7_12_20 : Pattern := ⟨7,12,20,by decide,by decide,by decide⟩

theorem ready7_12_20 : c7_12_20.Ready 46 :=
  c7_12_20.prepare (d:=15) (g:=4) (j:=2) (L:=3) (mods:=[5, 7, 3, 8, 9])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row7_12_20x1 : Row.Valid 11 51 ⟨7,12,20⟩ :=
  Row.certifyTrial (d:=1) ready7_12_20 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c7_11_26 : Pattern := ⟨7,11,26,by decide,by decide,by decide⟩

theorem ready7_11_26 : c7_11_26.Ready 42 :=
  c7_11_26.prepare (d:=286) (g:=1) (j:=2) (L:=3) (mods:=[5, 3, 8, 7, 9, 11, 13, 16])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row7_11_26x1 : Row.Valid 11 51 ⟨7,11,26⟩ :=
  Row.certifyTrial (d:=1) ready7_11_26 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c7_11_22 : Pattern := ⟨7,11,22,by decide,by decide,by decide⟩

theorem ready7_11_22 : c7_11_22.Ready 43 :=
  c7_11_22.prepare (d:=2) (g:=11) (j:=2) (L:=3) (mods:=[7, 3, 8, 5, 9, 32])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row7_11_22x1 : Row.Valid 11 51 ⟨7,11,22⟩ :=
  Row.certifyTrial (d:=1) ready7_11_22 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c7_11_21 : Pattern := ⟨7,11,21,by decide,by decide,by decide⟩

theorem ready7_11_21 : c7_11_21.Ready 38 :=
  c7_11_21.prepare (d:=231) (g:=1) (j:=2) (L:=3) (mods:=[5, 8, 3, 11, 16, 9])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row7_11_21x1 : Row.Valid 11 51 ⟨7,11,21⟩ :=
  Row.certifyTrial (d:=1) ready7_11_21 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c7_11_20 : Pattern := ⟨7,11,20,by decide,by decide,by decide⟩

theorem ready7_11_20 : c7_11_20.Ready 55 :=
  c7_11_20.prepare (d:=55) (g:=2) (j:=2) (L:=3) (mods:=[3, 8, 5, 7, 11, 13, 32])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row7_11_20x1 : Row.Valid 11 51 ⟨7,11,20⟩ :=
  Row.certifyTrial (d:=1) ready7_11_20 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c7_10_24 : Pattern := ⟨7,10,24,by decide,by decide,by decide⟩

theorem ready7_10_24 : c7_10_24.Ready 54 :=
  c7_10_24.prepare (d:=15) (g:=4) (j:=2) (L:=3) (mods:=[3, 8, 7, 16])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row7_10_24x1 : Row.Valid 11 51 ⟨7,10,24⟩ :=
  Row.certifyTrial (d:=1) ready7_10_24 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c7_10_23 : Pattern := ⟨7,10,23,by decide,by decide,by decide⟩

theorem ready7_10_23 : c7_10_23.Ready 43 :=
  c7_10_23.prepare (d:=230) (g:=1) (j:=2) (L:=3) (mods:=[5, 8, 9, 7, 23, 13])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row7_10_23x1 : Row.Valid 11 51 ⟨7,10,23⟩ :=
  Row.certifyTrial (d:=1) ready7_10_23 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB
