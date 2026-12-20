/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Stencil

@[expose] public section


namespace Rudin.Stencil

set_option maxHeartbeats 16000000
set_option maxRecDepth 8192

def st10920 : List Mask := [
  ⟨11,7,0x23b,0xb716e2dc5b8b716e2dc5b8b716e2dc5b8b716e2dc5b8b716e2dc5b8b716e2dc5b8b716e2dc5b8b716e2dc5b8b716e2dc5⟩,
  ⟨17,3,0x1a317,0x973a4b9d25ce92e74973a4b9d25ce92e74973a4b9d25ce92e74973a4b9d25ce92e74973a4b9d25ce92e74973a4b9d25ce9⟩,
  ⟨19,15,0x30af3,0xf50d9ea1b3d4367a86cf50d9ea1b3d4367a86cf50d9ea1b3d4367a86cf50d9ea1b3d4367a86cf50d9ea1b3d4367a86cf50d⟩,
  ⟨23,9,0x5335f,0xaf85335f0a66be14cd7c299af85335f0a66be14cd7c299af85335f0a66be14cd7c299af85335f0a66be14cd7c299af85335f⟩,
  ⟨29,20,0x13d122f3,0x27a245e73d122f39e89179cf448bce7a245e73d122f39e89179cf448bce7a245e73d122f39e89179cf448bce7a245e73d122f3⟩,
  ⟨31,4,0x121d47b7,0xb921d47b7243a8f6e48751edc90ea3db921d47b7243a8f6e48751edc90ea3db921d47b7243a8f6e48751edc90ea3db921d47b7⟩,
  ⟨37,15,0x165e211e9b,0x32a6877b8595343bdc2ca9a1dee1654d0ef70b2a6877b8595343bdc2ca9a1dee1654d0ef70b2a6877b8595343bdc2ca9a1dee165⟩]

theorem step10920 : run 10920 st10920 = true := by decide +kernel

end Rudin.Stencil
