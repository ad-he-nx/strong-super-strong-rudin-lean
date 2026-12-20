/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.FinishEight

@[expose] public section


namespace Rudin.Elliptic

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem check124seven : e124.kills 1 7 56 = true := by decide +kernel
theorem check124three : e124.kills 1 (-3) 56 = true := by decide +kernel
theorem check125seven : e125.kills 1 7 72 = true := by decide +kernel

theorem eightTests : EightTests := ⟨check124seven,check124three,check125seven⟩

end Rudin.Elliptic
