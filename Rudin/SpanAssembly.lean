/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.SpanOrientation
public import Rudin.Plus.Total
public import Rudin.Plus.CornerAll
public import Pivot.SmallWideCutAll

@[expose] public section


/-! All inputs here are theorems with their certificates checked in Lean. -/
namespace Rudin.Span

theorem initial21 : Initial 21 :=
  Turn.initial RudinSmall.Plus.Dual.packed RudinSmall.Dual.allDone
    RudinSmall.Plus.Corner.allDone

end Rudin.Span
