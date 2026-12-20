module

/- Adapted from Evan Sinclair Smith, Pivot.SmallWideMerge000.
Inclusive spans and an additional test for ties. See NOTICE-Smith. -/

public import Rudin.Plus.Pack
public import Rudin.Plus.Group001
public import Rudin.Plus.Group002
public import Rudin.Plus.Group003
public import Rudin.Plus.Group004
public import Rudin.Plus.Group005
public import Rudin.Plus.Group006
public import Rudin.Plus.Group007
public import Rudin.Plus.Group008
public import Rudin.Plus.Group009
public import Rudin.Plus.Group010
public import Rudin.Plus.Group011
public import Rudin.Plus.Group012
public import Rudin.Plus.Group013
public import Rudin.Plus.Group014
public import Rudin.Plus.Group015
public import Rudin.Plus.Group016

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 80000000
namespace RudinSmall.Plus.Dual

def roster000 : List (ℕ × ℕ × ℕ) :=
  [(1,2,4),
    (1,2,5),
    (1,2,6),
    (1,2,7),
    (1,2,8),
    (1,2,9),
    (1,2,10),
    (1,2,11),
    (1,2,13),
    (1,2,14),
    (1,2,16),
    (1,2,17),
    (1,2,19),
    (1,2,20),
    (1,2,21),
    (1,2,24),
    (1,2,25),
    (1,2,27),
    (1,2,28),
    (1,2,29),
    (1,2,30),
    (1,2,32),
    (1,2,33),
    (1,2,36),
    (1,2,38),
    (1,3,5),
    (1,3,6),
    (1,3,7),
    (1,3,8),
    (1,3,9),
    (1,3,10),
    (1,3,11),
    (1,3,12),
    (1,3,13),
    (1,3,16),
    (1,3,18),
    (1,3,19),
    (1,3,22),
    (1,3,23)]

theorem clear000 : TableClear roster000 :=
  ⟨RudinSmall.Plus.Early.core0001,
    RudinSmall.Plus.Early.core0002,
    RudinSmall.Plus.Early.core0003,
    RudinSmall.Plus.Early.core0004,
    RudinSmall.Plus.Early.core0005,
    RudinSmall.Plus.Early.core0006,
    RudinSmall.Plus.Early.core0007,
    RudinSmall.Plus.Early.core0008,
    RudinSmall.Plus.Early.core0009,
    RudinSmall.Plus.Early.core0010,
    RudinSmall.Plus.Early.core0011,
    RudinSmall.Plus.Early.core0012,
    RudinSmall.Plus.Early.core0013,
    RudinSmall.Plus.Early.core0014,
    RudinSmall.Plus.Early.core0015,
    RudinSmall.Plus.Early.core0016,
    RudinSmall.Plus.Early.core0017,
    RudinSmall.Plus.Early.core0018,
    RudinSmall.Plus.Early.core0019,
    RudinSmall.Plus.Early.core0020,
    RudinSmall.Plus.Early.core0021,
    RudinSmall.Plus.Early.core0022,
    RudinSmall.Plus.Early.core0023,
    RudinSmall.Plus.Early.core0024,
    RudinSmall.Plus.Early.core0025,
    RudinSmall.Plus.Early.core0026,
    RudinSmall.Plus.Early.core0027,
    RudinSmall.Plus.Early.core0028,
    RudinSmall.Plus.Early.core0029,
    RudinSmall.Plus.Early.core0030,
    RudinSmall.Plus.Early.core0031,
    RudinSmall.Plus.Early.core0032,
    RudinSmall.Plus.Early.core0033,
    RudinSmall.Plus.Early.core0034,
    RudinSmall.Plus.Early.core0035,
    RudinSmall.Plus.Early.core0036,
    RudinSmall.Plus.Early.core0037,
    RudinSmall.Plus.Early.core0038,
    RudinSmall.Plus.Early.core0039, True.intro⟩

theorem packed000 : PackedOK (tableBits roster000) :=
  TableClear.packed clear000


end RudinSmall.Plus.Dual
