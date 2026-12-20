/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Stencil

@[expose] public section


namespace Rudin.Stencil

set_option maxHeartbeats 16000000
set_option maxRecDepth 8192

def st17160 : List Mask := [
  ⟨17,5,0x1a317,0x973a4b9d25ce92e74973a4b9d25ce92e74973a4b9d25ce92e74973a4b9d25ce92e74973a4b9d25ce92e74973a4b9d25ce9⟩,
  ⟨19,13,0x30af3,0xf50d9ea1b3d4367a86cf50d9ea1b3d4367a86cf50d9ea1b3d4367a86cf50d9ea1b3d4367a86cf50d9ea1b3d4367a86cf50d⟩,
  ⟨23,12,0x5335f,0xaf85335f0a66be14cd7c299af85335f0a66be14cd7c299af85335f0a66be14cd7c299af85335f0a66be14cd7c299af85335f⟩,
  ⟨29,18,0x13d122f3,0x185dba1ac2edd0d6176e86b0bb743585dba1ac2edd0d6176e86b0bb743585dba1ac2edd0d6176e86b0bb743585dba1ac2edd0d⟩,
  ⟨31,11,0x121d47b7,0x4ede2b849dbc57093b78ae1276f15c24ede2b849dbc57093b78ae1276f15c24ede2b849dbc57093b78ae1276f15c24ede2b849⟩,
  ⟨37,23,0x165e211e9b,0x32a6877b8595343bdc2ca9a1dee1654d0ef70b2a6877b8595343bdc2ca9a1dee1654d0ef70b2a6877b8595343bdc2ca9a1dee165⟩,
  ⟨41,28,0x1b382b50737,0x32498fa95f1924c7d4af8c9263ea57c64931f52be32498fa95f1924c7d4af8c9263ea57c64931f52be32498fa95f1924c7d4af8c9⟩]

theorem step17160 : run 17160 st17160 = true := by decide +kernel

end Rudin.Stencil
