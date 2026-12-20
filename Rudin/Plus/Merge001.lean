module

/- Adapted from Evan Sinclair Smith, Pivot.SmallWideMerge001.
Inclusive spans and an additional test for ties. See NOTICE-Smith. -/

public import Rudin.Plus.Pack
public import Rudin.Plus.Group017
public import Rudin.Plus.Group018
public import Rudin.Plus.Group019
public import Rudin.Plus.Group020
public import Rudin.Plus.Group021
public import Rudin.Plus.Group022
public import Rudin.Plus.Group023
public import Rudin.Plus.Group024
public import Rudin.Plus.Group025
public import Rudin.Plus.Group026
public import Rudin.Plus.Group027
public import Rudin.Plus.Group028
public import Rudin.Plus.Group029
public import Rudin.Plus.Group030
public import Rudin.Plus.Group031
public import Rudin.Plus.Group032

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 80000000
namespace RudinSmall.Plus.Dual

def roster001 : List (ℕ × ℕ × ℕ) :=
  [(1,3,24),
    (1,3,25),
    (1,3,27),
    (1,3,30),
    (1,3,32),
    (1,3,33),
    (1,3,35),
    (1,3,37),
    (1,3,38),
    (1,3,39),
    (1,3,40),
    (1,3,41),
    (1,4,6),
    (1,4,7),
    (1,4,8),
    (1,4,10),
    (1,4,12),
    (1,4,13),
    (1,4,15),
    (1,4,17),
    (1,4,19),
    (1,4,20),
    (1,4,21),
    (1,4,22),
    (1,4,24),
    (1,4,26),
    (1,4,28),
    (1,4,29),
    (1,4,30),
    (1,4,31),
    (1,4,32),
    (1,4,33),
    (1,4,35),
    (1,4,40),
    (1,5,8),
    (1,5,9),
    (1,5,10),
    (1,5,11),
    (1,5,12),
    (1,5,13),
    (1,5,14),
    (1,5,16),
    (1,5,17),
    (1,5,19),
    (1,5,20),
    (1,5,24),
    (1,5,25),
    (1,5,27),
    (1,5,28),
    (1,5,29),
    (1,5,32),
    (1,5,34),
    (1,5,36),
    (1,5,37),
    (1,5,39),
    (1,6,8),
    (1,6,9)]

theorem clear001 : TableClear roster001 :=
  ⟨RudinSmall.Plus.Early.core0040,
    RudinSmall.Plus.Early.core0041,
    RudinSmall.Plus.Early.core0042,
    RudinSmall.Plus.Early.core0043,
    RudinSmall.Plus.Early.core0044,
    RudinSmall.Plus.Early.core0045,
    RudinSmall.Plus.Early.core0046,
    RudinSmall.Plus.Early.core0047,
    RudinSmall.Plus.Early.core0048,
    RudinSmall.Plus.Early.core0049,
    RudinSmall.Plus.Early.core0050,
    RudinSmall.Plus.Early.core0051,
    RudinSmall.Plus.Early.core0052,
    RudinSmall.Plus.Early.core0053,
    RudinSmall.Plus.Early.core0054,
    RudinSmall.Plus.Early.core0055,
    RudinSmall.Plus.Early.core0056,
    RudinSmall.Plus.Early.core0057,
    RudinSmall.Plus.Early.core0058,
    RudinSmall.Plus.Early.core0059,
    RudinSmall.Plus.Early.core0060,
    RudinSmall.Plus.Early.core0061,
    RudinSmall.Plus.Early.core0062,
    RudinSmall.Plus.Early.core0063,
    RudinSmall.Plus.Early.core0064,
    RudinSmall.Plus.Early.core0065,
    RudinSmall.Plus.Early.core0066,
    RudinSmall.Plus.Early.core0067,
    RudinSmall.Plus.Early.core0068,
    RudinSmall.Plus.Early.core0069,
    RudinSmall.Plus.Early.core0070,
    RudinSmall.Plus.Early.core0071,
    RudinSmall.Plus.Early.core0072,
    RudinSmall.Plus.Early.core0073,
    RudinSmall.Plus.Early.core0074,
    RudinSmall.Plus.Early.core0075,
    RudinSmall.Plus.Early.core0076,
    RudinSmall.Plus.Early.core0077,
    RudinSmall.Plus.Early.core0078,
    RudinSmall.Plus.Early.core0079,
    RudinSmall.Plus.Early.core0080,
    RudinSmall.Plus.Early.core0081,
    RudinSmall.Plus.Early.core0082,
    RudinSmall.Plus.Early.core0083,
    RudinSmall.Plus.Early.core0084,
    RudinSmall.Plus.Early.core0085,
    RudinSmall.Plus.Early.core0086,
    RudinSmall.Plus.Early.core0087,
    RudinSmall.Plus.Early.core0088,
    RudinSmall.Plus.Early.core0089,
    RudinSmall.Plus.Early.core0090,
    RudinSmall.Plus.Early.core0091,
    RudinSmall.Plus.Early.core0092,
    RudinSmall.Plus.Early.core0093,
    RudinSmall.Plus.Early.core0094,
    RudinSmall.Plus.Early.core0095,
    RudinSmall.Plus.Early.core0096, True.intro⟩

theorem packed001 : PackedOK (tableBits roster001) :=
  TableClear.packed clear001


end RudinSmall.Plus.Dual
