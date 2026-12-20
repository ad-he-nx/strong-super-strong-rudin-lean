module

/- Adapted from Evan Sinclair Smith, Pivot.SmallWideTotal.
Inclusive spans and an additional test for ties. See NOTICE-Smith. -/

public import Pivot.SmallWideNumber
public import Rudin.Plus.Merge000
public import Rudin.Plus.Merge001
public import Rudin.Plus.Merge002
public import Rudin.Plus.Merge003
public import Rudin.Plus.Merge004
public import Rudin.Plus.Merge005
public import Rudin.Plus.Merge006
public import Rudin.Plus.Merge007
public import Rudin.Plus.Merge008
public import Rudin.Plus.Merge009
public import Rudin.Plus.Merge010
public import Rudin.Plus.Merge011
public import Rudin.Plus.Merge012
public import Rudin.Plus.Merge013
public import Rudin.Plus.Merge014
public import Rudin.Plus.Merge015
public import Rudin.Plus.Merge016
public import Rudin.Plus.Merge017
public import Rudin.Plus.Merge018
public import Rudin.Plus.Merge019
public import Rudin.Plus.Merge020

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 80000000
namespace RudinSmall.Plus.Dual
open RudinSmall.Dual (bans)

def aggregate : ℕ := ((((tableBits roster000 ||| tableBits roster001) ||| (tableBits roster002 ||| (tableBits roster003 ||| tableBits roster004))) ||| ((tableBits roster005 ||| tableBits roster006) ||| (tableBits roster007 ||| (tableBits roster008 ||| tableBits roster009)))) ||| (((tableBits roster010 ||| tableBits roster011) ||| (tableBits roster012 ||| (tableBits roster013 ||| tableBits roster014))) ||| ((tableBits roster015 ||| (tableBits roster016 ||| tableBits roster017)) ||| (tableBits roster018 ||| (tableBits roster019 ||| tableBits roster020)))))

theorem table_exact : bans = aggregate := by decide +kernel

theorem packed : PackedOK bans := by
  rw [table_exact]
  exact (PackedOK.merge (PackedOK.merge (PackedOK.merge (PackedOK.merge packed000 packed001) (PackedOK.merge packed002 (PackedOK.merge packed003 packed004))) (PackedOK.merge (PackedOK.merge packed005 packed006) (PackedOK.merge packed007 (PackedOK.merge packed008 packed009)))) (PackedOK.merge (PackedOK.merge (PackedOK.merge packed010 packed011) (PackedOK.merge packed012 (PackedOK.merge packed013 packed014))) (PackedOK.merge (PackedOK.merge packed015 (PackedOK.merge packed016 packed017)) (PackedOK.merge packed018 (PackedOK.merge packed019 packed020)))))


end RudinSmall.Plus.Dual
