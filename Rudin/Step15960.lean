/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Stencil

@[expose] public section


namespace Rudin.Stencil

set_option maxHeartbeats 16000000
set_option maxRecDepth 8192

def st15960 : List Mask := [
  ⟨11,10,0x23b,0xb716e2dc5b8b716e2dc5b8b716e2dc5b8b716e2dc5b8b716e2dc5b8b716e2dc5b8b716e2dc5b8b716e2dc5b8b716e2dc5⟩,
  ⟨13,3,0x161b,0x2c3761bb0dd86ec3761bb0dd86ec3761bb0dd86ec3761bb0dd86ec3761bb0dd86ec3761bb0dd86ec3761bb0dd86ec3761b⟩,
  ⟨17,11,0x1a317,0x973a4b9d25ce92e74973a4b9d25ce92e74973a4b9d25ce92e74973a4b9d25ce92e74973a4b9d25ce92e74973a4b9d25ce9⟩,
  ⟨23,11,0x5335f,0x50facca1f59943eb3287d6650facca1f59943eb3287d6650facca1f59943eb3287d6650facca1f59943eb3287d6650facca1⟩,
  ⟨29,3,0x13d122f3,0x185dba1ac2edd0d6176e86b0bb743585dba1ac2edd0d6176e86b0bb743585dba1ac2edd0d6176e86b0bb743585dba1ac2edd0d⟩,
  ⟨31,6,0x121d47b7,0x4ede2b849dbc57093b78ae1276f15c24ede2b849dbc57093b78ae1276f15c24ede2b849dbc57093b78ae1276f15c24ede2b849⟩,
  ⟨37,20,0x165e211e9b,0x32a6877b8595343bdc2ca9a1dee1654d0ef70b2a6877b8595343bdc2ca9a1dee1654d0ef70b2a6877b8595343bdc2ca9a1dee165⟩]

theorem step15960 : run 15960 st15960 = true := by decide +kernel

end Rudin.Stencil
