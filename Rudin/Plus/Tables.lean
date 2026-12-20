module

/- Adapted from Evan Sinclair Smith, Pivot.SmallWideTables.
Inclusive spans and an additional test for ties. See NOTICE-Smith. -/

public import Rudin.Plus.Tables311To347
public import Rudin.Plus.Tables349To379
public import Rudin.Plus.Tables383To419
public import Rudin.Plus.Tables421To449
public import Rudin.Plus.Tables457To487

@[expose] public section

set_option autoImplicit false
namespace RudinEC.SpanExtra.Shared

def tables : List Table := [t311, t313, t317, t331, t337, t347, t349, t353, t359, t367, t373, t379, t383, t389, t397, t401, t409, t419, t421, t431, t433, t439, t443, t449, t457, t461, t463, t467, t479, t487]


end RudinEC.SpanExtra.Shared
