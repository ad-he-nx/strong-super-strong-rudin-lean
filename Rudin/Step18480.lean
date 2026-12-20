/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Stencil

@[expose] public section


namespace Rudin.Stencil

set_option maxHeartbeats 16000000
set_option maxRecDepth 8192

def st18480 : List Mask := [
  ⟨13,2,0x161b,0x13ca9e54f2a7953ca9e54f2a7953ca9e54f2a7953ca9e54f2a7953ca9e54f2a7953ca9e54f2a7953ca9e54f2a7953ca9e5⟩,
  ⟨17,1,0x1a317,0x3e8c5f462fa317d18be8c5f462fa317d18be8c5f462fa317d18be8c5f462fa317d18be8c5f462fa317d18be8c5f462fa317⟩,
  ⟨19,8,0x30af3,0xf50d9ea1b3d4367a86cf50d9ea1b3d4367a86cf50d9ea1b3d4367a86cf50d9ea1b3d4367a86cf50d9ea1b3d4367a86cf50d⟩,
  ⟨23,21,0x5335f,0x50facca1f59943eb3287d6650facca1f59943eb3287d6650facca1f59943eb3287d6650facca1f59943eb3287d6650facca1⟩,
  ⟨29,25,0x13d122f3,0x27a245e73d122f39e89179cf448bce7a245e73d122f39e89179cf448bce7a245e73d122f39e89179cf448bce7a245e73d122f3⟩,
  ⟨31,8,0x121d47b7,0xb921d47b7243a8f6e48751edc90ea3db921d47b7243a8f6e48751edc90ea3db921d47b7243a8f6e48751edc90ea3db921d47b7⟩,
  ⟨37,24,0x165e211e9b,0x32a6877b8595343bdc2ca9a1dee1654d0ef70b2a6877b8595343bdc2ca9a1dee1654d0ef70b2a6877b8595343bdc2ca9a1dee165⟩]

theorem step18480 : run 18480 st18480 = true := by decide +kernel

end Rudin.Stencil
