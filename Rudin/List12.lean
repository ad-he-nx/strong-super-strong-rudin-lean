/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Broad00
public import Rudin.Broad01
public import Rudin.Broad02
public import Rudin.Broad03
public import Rudin.Broad04
public import Rudin.Broad05
public import Rudin.Broad06
public import Rudin.Broad07
public import Rudin.Broad08
public import Rudin.Broad09
public import Rudin.Broad10
public import Rudin.Broad11
public import Rudin.Broad12
public import Rudin.Broad13
public import Rudin.Broad14
public import Rudin.Broad15
public import Rudin.Broad16
public import Rudin.Broad17

@[expose] public section


namespace Rudin.Elliptic.Tables
open PC

set_option maxHeartbeats 24000000
set_option maxRecDepth 16384

def list12 : List Row := [
  ⟨1,10,12⟩,
  ⟨1,10,13⟩,
  ⟨1,10,16⟩,
  ⟨1,11,14⟩,
  ⟨1,11,15⟩,
  ⟨1,2,10⟩,
  ⟨2,4,20⟩,
  ⟨1,2,11⟩,
  ⟨2,4,22⟩,
  ⟨1,2,13⟩,
  ⟨1,2,14⟩,
  ⟨1,2,16⟩,
  ⟨1,2,17⟩,
  ⟨1,2,19⟩,
  ⟨1,2,20⟩,
  ⟨1,2,21⟩,
  ⟨1,2,4⟩,
  ⟨2,4,8⟩,
  ⟨3,6,12⟩,
  ⟨4,8,16⟩,
  ⟨5,10,20⟩,
  ⟨1,2,5⟩,
  ⟨2,4,10⟩,
  ⟨3,6,15⟩,
  ⟨4,8,20⟩,
  ⟨1,2,6⟩,
  ⟨2,4,12⟩,
  ⟨3,6,18⟩,
  ⟨1,2,8⟩,
  ⟨2,4,16⟩,
  ⟨1,2,9⟩,
  ⟨2,4,18⟩,
  ⟨1,3,11⟩,
  ⟨2,6,22⟩,
  ⟨1,3,12⟩,
  ⟨1,3,13⟩,
  ⟨1,3,16⟩,
  ⟨1,3,18⟩,
  ⟨1,3,19⟩,
  ⟨1,3,22⟩,
  ⟨1,3,5⟩,
  ⟨2,6,10⟩,
  ⟨3,9,15⟩,
  ⟨4,12,20⟩,
  ⟨1,3,7⟩,
  ⟨2,6,14⟩,
  ⟨3,9,21⟩,
  ⟨1,3,8⟩,
  ⟨2,6,16⟩,
  ⟨1,3,9⟩,
  ⟨2,6,18⟩,
  ⟨1,4,10⟩,
  ⟨2,8,20⟩,
  ⟨1,4,12⟩,
  ⟨1,4,13⟩,
  ⟨1,4,15⟩,
  ⟨1,4,17⟩,
  ⟨1,4,19⟩,
  ⟨1,4,20⟩,
  ⟨1,4,21⟩,
  ⟨1,4,22⟩,
  ⟨1,4,6⟩,
  ⟨2,8,12⟩,
  ⟨3,12,18⟩,
  ⟨1,4,7⟩,
  ⟨2,8,14⟩,
  ⟨3,12,21⟩,
  ⟨1,4,8⟩,
  ⟨2,8,16⟩,
  ⟨1,5,10⟩,
  ⟨2,10,20⟩,
  ⟨1,5,11⟩,
  ⟨2,10,22⟩,
  ⟨1,5,13⟩,
  ⟨1,5,14⟩,
  ⟨1,5,17⟩,
  ⟨1,5,19⟩,
  ⟨1,5,20⟩,
  ⟨1,5,9⟩,
  ⟨2,10,18⟩,
  ⟨1,6,12⟩,
  ⟨1,6,16⟩,
  ⟨1,6,17⟩,
  ⟨1,6,18⟩,
  ⟨1,6,19⟩,
  ⟨1,6,22⟩,
  ⟨1,6,8⟩,
  ⟨2,12,16⟩,
  ⟨1,6,9⟩,
  ⟨2,12,18⟩,
  ⟨1,7,10⟩,
  ⟨2,14,20⟩,
  ⟨1,7,11⟩,
  ⟨2,14,22⟩,
  ⟨1,7,16⟩,
  ⟨1,7,17⟩,
  ⟨1,7,21⟩,
  ⟨1,7,9⟩,
  ⟨2,14,18⟩,
  ⟨1,8,11⟩,
  ⟨2,16,22⟩,
  ⟨1,8,12⟩,
  ⟨1,8,18⟩,
  ⟨1,9,11⟩,
  ⟨2,18,22⟩,
  ⟨1,9,13⟩,
  ⟨1,9,14⟩,
  ⟨1,9,15⟩,
  ⟨1,9,17⟩,
  ⟨1,9,18⟩,
  ⟨2,10,15⟩,
  ⟨2,11,14⟩,
  ⟨2,3,10⟩,
  ⟨4,6,20⟩,
  ⟨2,3,11⟩,
  ⟨4,6,22⟩,
  ⟨2,3,12⟩,
  ⟨2,3,13⟩,
  ⟨2,3,14⟩,
  ⟨2,3,15⟩,
  ⟨2,3,16⟩,
  ⟨2,3,17⟩,
  ⟨2,3,20⟩,
  ⟨2,3,6⟩,
  ⟨4,6,12⟩,
  ⟨6,9,18⟩,
  ⟨2,3,7⟩,
  ⟨4,6,14⟩,
  ⟨6,9,21⟩,
  ⟨2,3,8⟩,
  ⟨4,6,16⟩,
  ⟨2,3,9⟩,
  ⟨4,6,18⟩,
  ⟨2,4,13⟩,
  ⟨2,4,17⟩,
  ⟨2,4,21⟩,
  ⟨2,4,7⟩,
  ⟨4,8,14⟩,
  ⟨6,12,21⟩,
  ⟨2,4,9⟩,
  ⟨4,8,18⟩,
  ⟨2,5,10⟩,
  ⟨4,10,20⟩,
  ⟨2,5,11⟩,
  ⟨4,10,22⟩,
  ⟨2,5,13⟩,
  ⟨2,5,16⟩,
  ⟨2,5,17⟩,
  ⟨2,5,18⟩,
  ⟨2,5,19⟩,
  ⟨2,5,21⟩,
  ⟨2,5,8⟩,
  ⟨4,10,16⟩,
  ⟨2,6,11⟩,
  ⟨4,12,22⟩,
  ⟨2,6,15⟩,
  ⟨2,6,17⟩,
  ⟨2,6,21⟩,
  ⟨2,6,9⟩,
  ⟨4,12,18⟩,
  ⟨2,7,10⟩,
  ⟨4,14,20⟩,
  ⟨2,7,11⟩,
  ⟨4,14,22⟩,
  ⟨2,7,14⟩,
  ⟨2,7,16⟩,
  ⟨2,7,18⟩,
  ⟨2,7,20⟩,
  ⟨2,8,15⟩,
  ⟨2,8,17⟩,
  ⟨2,8,21⟩,
  ⟨2,9,12⟩,
  ⟨2,9,15⟩,
  ⟨2,9,19⟩,
  ⟨3,10,16⟩,
  ⟨3,10,17⟩,
  ⟨3,11,15⟩,
  ⟨3,4,10⟩,
  ⟨6,8,20⟩,
  ⟨3,4,12⟩,
  ⟨3,4,13⟩,
  ⟨3,4,14⟩,
  ⟨3,4,15⟩,
  ⟨3,4,16⟩,
  ⟨3,4,17⟩,
  ⟨3,4,18⟩,
  ⟨3,4,20⟩,
  ⟨3,4,22⟩,
  ⟨3,4,8⟩,
  ⟨6,8,16⟩,
  ⟨3,4,9⟩,
  ⟨6,8,18⟩,
  ⟨3,5,10⟩,
  ⟨6,10,20⟩,
  ⟨3,5,11⟩,
  ⟨6,10,22⟩,
  ⟨3,5,12⟩,
  ⟨3,5,15⟩,
  ⟨3,5,17⟩,
  ⟨3,5,19⟩,
  ⟨3,5,21⟩,
  ⟨3,5,9⟩,
  ⟨6,10,18⟩,
  ⟨3,6,11⟩,
  ⟨6,12,22⟩,
  ⟨3,6,13⟩,
  ⟨3,6,14⟩,
  ⟨3,6,16⟩,
  ⟨3,6,19⟩,
  ⟨3,6,20⟩,
  ⟨3,7,11⟩,
  ⟨6,14,22⟩,
  ⟨3,7,12⟩,
  ⟨3,7,13⟩,
  ⟨3,7,15⟩,
  ⟨3,7,19⟩,
  ⟨3,7,20⟩,
  ⟨3,7,21⟩,
  ⟨3,7,22⟩,
  ⟨3,8,12⟩,
  ⟨3,8,16⟩,
  ⟨3,8,20⟩,
  ⟨3,8,21⟩,
  ⟨3,9,13⟩,
  ⟨3,9,14⟩,
  ⟨3,9,16⟩,
  ⟨3,9,17⟩,
  ⟨4,10,15⟩,
  ⟨4,5,10⟩,
  ⟨8,10,20⟩,
  ⟨4,5,11⟩,
  ⟨8,10,22⟩,
  ⟨4,5,12⟩,
  ⟨4,5,13⟩,
  ⟨4,5,14⟩,
  ⟨4,5,15⟩,
  ⟨4,5,16⟩,
  ⟨4,5,18⟩,
  ⟨4,5,19⟩,
  ⟨4,5,20⟩,
  ⟨4,5,21⟩,
  ⟨4,5,22⟩,
  ⟨4,6,13⟩,
  ⟨4,6,15⟩,
  ⟨4,6,17⟩,
  ⟨4,6,19⟩,
  ⟨4,7,12⟩,
  ⟨4,7,14⟩,
  ⟨4,7,16⟩,
  ⟨4,7,17⟩,
  ⟨4,7,19⟩,
  ⟨4,7,21⟩,
  ⟨4,7,22⟩,
  ⟨4,8,13⟩,
  ⟨4,8,15⟩,
  ⟨4,8,21⟩,
  ⟨4,9,14⟩,
  ⟨4,9,15⟩,
  ⟨4,9,18⟩,
  ⟨5,10,17⟩,
  ⟨5,13,22⟩,
  ⟨5,6,12⟩,
  ⟨5,6,13⟩,
  ⟨5,6,14⟩,
  ⟨5,6,15⟩,
  ⟨5,6,16⟩,
  ⟨5,6,17⟩,
  ⟨5,6,18⟩,
  ⟨5,6,19⟩,
  ⟨5,6,20⟩,
  ⟨5,7,13⟩,
  ⟨5,7,16⟩,
  ⟨5,7,17⟩,
  ⟨5,7,18⟩,
  ⟨5,7,19⟩,
  ⟨5,7,20⟩,
  ⟨5,8,14⟩,
  ⟨5,8,17⟩,
  ⟨5,8,18⟩,
  ⟨5,8,20⟩,
  ⟨5,9,16⟩,
  ⟨5,9,17⟩,
  ⟨6,7,15⟩,
  ⟨6,7,16⟩,
  ⟨6,7,17⟩,
  ⟨6,7,18⟩,
  ⟨6,7,20⟩,
  ⟨6,7,21⟩,
  ⟨6,7,22⟩,
  ⟨6,8,15⟩,
  ⟨6,8,17⟩,
  ⟨6,8,19⟩,
  ⟨6,9,16⟩,
  ⟨7,8,16⟩,
  ⟨7,8,19⟩,
  ⟨7,9,18⟩,
  ⟨10,11,23⟩,
  ⟨10,11,24⟩,
  ⟨10,11,25⟩,
  ⟨10,12,23⟩,
  ⟨2,20,24⟩,
  ⟨2,20,26⟩,
  ⟨1,10,19⟩,
  ⟨1,10,23⟩,
  ⟨1,10,24⟩,
  ⟨1,10,26⟩,
  ⟨2,22,28⟩,
  ⟨1,11,16⟩,
  ⟨1,11,17⟩,
  ⟨1,11,19⟩,
  ⟨1,11,22⟩,
  ⟨1,11,24⟩,
  ⟨1,12,16⟩,
  ⟨1,12,20⟩,
  ⟨1,12,23⟩,
  ⟨1,13,15⟩,
  ⟨1,13,16⟩,
  ⟨1,13,19⟩,
  ⟨1,13,21⟩,
  ⟨1,14,16⟩,
  ⟨1,14,17⟩,
  ⟨2,4,26⟩,
  ⟨2,4,28⟩,
  ⟨1,2,24⟩,
  ⟨1,2,25⟩,
  ⟨1,2,27⟩,
  ⟨1,2,28⟩,
  ⟨1,2,29⟩,
  ⟨6,12,24⟩,
  ⟨7,14,28⟩,
  ⟨5,10,25⟩,
  ⟨4,8,24⟩,
  ⟨3,6,24⟩,
  ⟨3,6,27⟩,
  ⟨2,6,24⟩,
  ⟨2,6,26⟩,
  ⟨1,3,23⟩,
  ⟨1,3,24⟩,
  ⟨1,3,25⟩,
  ⟨1,3,27⟩,
  ⟨5,15,25⟩,
  ⟨4,12,28⟩,
  ⟨3,9,24⟩,
  ⟨3,9,27⟩,
  ⟨2,8,24⟩,
  ⟨2,8,26⟩,
  ⟨1,4,24⟩,
  ⟨1,4,26⟩,
  ⟨1,4,28⟩,
  ⟨1,4,29⟩,
  ⟨4,16,24⟩,
  ⟨4,16,28⟩,
  ⟨3,12,24⟩,
  ⟨2,10,26⟩,
  ⟨2,10,28⟩,
  ⟨1,5,24⟩,
  ⟨1,5,25⟩,
  ⟨1,5,27⟩,
  ⟨1,5,28⟩,
  ⟨1,5,29⟩,
  ⟨3,15,27⟩,
  ⟨2,12,24⟩,
  ⟨1,6,26⟩,
  ⟨1,6,27⟩,
  ⟨1,6,29⟩,
  ⟨3,18,24⟩,
  ⟨3,18,27⟩,
  ⟨1,7,23⟩,
  ⟨1,7,25⟩,
  ⟨1,7,28⟩,
  ⟨3,21,27⟩,
  ⟨2,16,24⟩,
  ⟨1,8,23⟩,
  ⟨1,8,25⟩,
  ⟨1,8,27⟩,
  ⟨1,8,28⟩,
  ⟨2,18,26⟩,
  ⟨2,18,28⟩,
  ⟨1,9,20⟩,
  ⟨1,9,21⟩,
  ⟨1,9,24⟩,
  ⟨1,9,29⟩,
  ⟨2,10,23⟩,
  ⟨2,10,27⟩,
  ⟨4,22,28⟩,
  ⟨2,11,16⟩,
  ⟨2,11,18⟩,
  ⟨2,11,22⟩,
  ⟨2,12,17⟩,
  ⟨2,12,19⟩,
  ⟨2,12,21⟩,
  ⟨2,12,23⟩,
  ⟨2,13,17⟩,
  ⟨2,13,18⟩,
  ⟨2,13,20⟩,
  ⟨2,14,17⟩,
  ⟨4,6,24⟩,
  ⟨4,6,26⟩,
  ⟨4,6,28⟩,
  ⟨2,3,18⟩,
  ⟨2,3,23⟩,
  ⟨2,3,27⟩,
  ⟨2,3,29⟩,
  ⟨8,12,24⟩,
  ⟨8,12,28⟩,
  ⟨6,9,24⟩,
  ⟨6,9,27⟩,
  ⟨4,8,26⟩,
  ⟨2,4,27⟩,
  ⟨2,4,29⟩,
  ⟨8,16,28⟩,
  ⟨6,12,27⟩,
  ⟨4,10,26⟩,
  ⟨2,5,23⟩,
  ⟨2,5,24⟩,
  ⟨2,5,25⟩,
  ⟨2,5,28⟩,
  ⟨2,5,29⟩,
  ⟨6,15,24⟩,
  ⟨2,6,25⟩,
  ⟨2,6,27⟩,
  ⟨6,18,27⟩,
  ⟨4,14,28⟩,
  ⟨2,7,23⟩,
  ⟨2,7,24⟩,
  ⟨2,8,23⟩,
  ⟨2,8,27⟩,
  ⟨2,8,29⟩,
  ⟨4,18,24⟩,
  ⟨2,9,25⟩,
  ⟨2,9,26⟩,
  ⟨2,9,28⟩,
  ⟨2,9,29⟩,
  ⟨3,10,18⟩,
  ⟨3,10,19⟩,
  ⟨3,10,26⟩,
  ⟨3,10,27⟩,
  ⟨3,11,17⟩,
  ⟨3,11,18⟩,
  ⟨3,11,22⟩,
  ⟨3,11,23⟩,
  ⟨3,12,16⟩,
  ⟨3,12,19⟩,
  ⟨3,12,20⟩,
  ⟨3,13,17⟩,
  ⟨3,13,19⟩,
  ⟨3,14,19⟩,
  ⟨6,8,24⟩,
  ⟨6,8,26⟩,
  ⟨6,8,28⟩,
  ⟨3,4,21⟩,
  ⟨3,4,23⟩,
  ⟨3,4,24⟩,
  ⟨3,4,25⟩,
  ⟨3,4,26⟩,
  ⟨3,4,27⟩,
  ⟨3,4,28⟩,
  ⟨9,12,24⟩,
  ⟨9,12,27⟩,
  ⟨6,10,24⟩,
  ⟨3,5,23⟩,
  ⟨3,5,25⟩,
  ⟨3,5,26⟩,
  ⟨3,5,27⟩,
  ⟨3,5,28⟩,
  ⟨9,15,27⟩,
  ⟨6,12,26⟩,
  ⟨6,12,28⟩,
  ⟨3,6,23⟩,
  ⟨3,6,25⟩,
  ⟨6,14,24⟩,
  ⟨6,14,26⟩,
  ⟨3,7,23⟩,
  ⟨3,7,26⟩,
  ⟨3,7,27⟩,
  ⟨3,7,28⟩,
  ⟨6,16,24⟩,
  ⟨3,8,26⟩,
  ⟨3,8,27⟩,
  ⟨3,8,28⟩,
  ⟨6,18,26⟩,
  ⟨6,18,28⟩,
  ⟨3,9,20⟩,
  ⟨3,9,22⟩,
  ⟨3,9,28⟩,
  ⟨3,9,29⟩,
  ⟨4,10,19⟩,
  ⟨4,10,25⟩,
  ⟨4,10,27⟩,
  ⟨4,11,16⟩,
  ⟨4,11,20⟩,
  ⟨4,11,23⟩,
  ⟨4,12,17⟩,
  ⟨4,12,19⟩,
  ⟨4,12,21⟩,
  ⟨4,12,23⟩,
  ⟨4,13,19⟩,
  ⟨4,13,20⟩,
  ⟨4,13,21⟩,
  ⟨4,15,22⟩,
  ⟨8,10,24⟩,
  ⟨8,10,26⟩,
  ⟨8,10,28⟩,
  ⟨4,5,23⟩,
  ⟨4,5,24⟩,
  ⟨4,5,25⟩,
  ⟨4,5,29⟩,
  ⟨8,12,26⟩,
  ⟨4,6,27⟩,
  ⟨8,14,24⟩,
  ⟨8,14,28⟩,
  ⟨4,7,24⟩,
  ⟨4,7,25⟩,
  ⟨4,7,28⟩,
  ⟨4,7,29⟩,
  ⟨8,16,26⟩,
  ⟨4,8,23⟩,
  ⟨4,8,25⟩,
  ⟨4,8,27⟩,
  ⟨4,8,29⟩,
  ⟨8,18,28⟩,
  ⟨4,9,19⟩,
  ⟨4,9,20⟩,
  ⟨4,9,21⟩,
  ⟨4,9,23⟩,
  ⟨4,9,24⟩,
  ⟨4,9,27⟩,
  ⟨4,9,28⟩,
  ⟨5,10,28⟩,
  ⟨5,11,19⟩,
  ⟨5,11,20⟩,
  ⟨5,11,21⟩,
  ⟨5,11,23⟩,
  ⟨5,11,24⟩,
  ⟨5,11,25⟩,
  ⟨5,12,18⟩,
  ⟨5,12,20⟩,
  ⟨5,13,19⟩,
  ⟨5,14,22⟩,
  ⟨10,12,24⟩,
  ⟨10,12,26⟩,
  ⟨10,12,28⟩,
  ⟨5,6,21⟩,
  ⟨5,6,23⟩,
  ⟨5,6,26⟩,
  ⟨5,6,27⟩,
  ⟨5,6,28⟩,
  ⟨10,14,26⟩,
  ⟨5,7,27⟩,
  ⟨10,16,28⟩,
  ⟨5,8,24⟩,
  ⟨5,8,29⟩,
  ⟨5,9,19⟩,
  ⟨5,9,21⟩,
  ⟨5,9,22⟩,
  ⟨5,9,23⟩,
  ⟨5,9,28⟩,
  ⟨6,10,17⟩,
  ⟨6,10,19⟩,
  ⟨6,10,27⟩,
  ⟨6,11,19⟩,
  ⟨6,11,22⟩,
  ⟨6,11,23⟩,
  ⟨6,13,21⟩,
  ⟨6,7,24⟩,
  ⟨6,7,25⟩,
  ⟨6,7,26⟩,
  ⟨6,7,27⟩,
  ⟨6,7,29⟩,
  ⟨6,9,20⟩,
  ⟨6,9,23⟩,
  ⟨6,9,25⟩,
  ⟨6,9,28⟩,
  ⟨6,9,29⟩,
  ⟨7,10,18⟩,
  ⟨7,10,19⟩,
  ⟨7,10,23⟩,
  ⟨7,10,24⟩,
  ⟨7,11,20⟩,
  ⟨7,11,21⟩,
  ⟨7,11,22⟩,
  ⟨7,11,26⟩,
  ⟨7,12,20⟩,
  ⟨7,12,21⟩,
  ⟨7,13,21⟩,
  ⟨7,8,22⟩,
  ⟨7,8,23⟩,
  ⟨7,8,25⟩,
  ⟨7,8,27⟩,
  ⟨7,8,28⟩,
  ⟨7,9,21⟩,
  ⟨7,9,22⟩,
  ⟨7,9,24⟩,
  ⟨7,9,25⟩,
  ⟨7,9,27⟩,
  ⟨7,9,28⟩,
  ⟨8,10,21⟩,
  ⟨8,10,23⟩,
  ⟨8,10,27⟩,
  ⟨8,11,20⟩,
  ⟨8,11,21⟩,
  ⟨8,11,22⟩,
  ⟨8,11,23⟩,
  ⟨8,11,24⟩,
  ⟨8,9,20⟩,
  ⟨8,9,21⟩,
  ⟨8,9,22⟩,
  ⟨8,9,23⟩,
  ⟨8,9,24⟩,
  ⟨8,9,25⟩,
  ⟨8,9,26⟩,
  ⟨8,9,28⟩,
  ⟨9,10,21⟩,
  ⟨9,10,22⟩,
  ⟨9,10,23⟩,
  ⟨9,10,24⟩,
  ⟨9,10,25⟩,
  ⟨9,11,23⟩,
  ⟨9,11,25⟩,
  ⟨9,12,22⟩,
  ⟨9,12,23⟩]

theorem checked12 : Row.Checked 12 57 list12 := by
  apply Row.cons row1_10_12x1
  apply Row.cons row1_10_13x1
  apply Row.cons row1_10_16x1
  apply Row.cons row1_11_14x1
  apply Row.cons row1_11_15x1
  apply Row.cons row1_2_10x1
  apply Row.cons row1_2_10x2
  apply Row.cons row1_2_11x1
  apply Row.cons row1_2_11x2
  apply Row.cons row1_2_13x1
  apply Row.cons row1_2_14x1
  apply Row.cons row1_2_16x1
  apply Row.cons row1_2_17x1
  apply Row.cons row1_2_19x1
  apply Row.cons row1_2_20x1
  apply Row.cons row1_2_21x1
  apply Row.cons row1_2_4x1
  apply Row.cons row1_2_4x2
  apply Row.cons row1_2_4x3
  apply Row.cons row1_2_4x4
  apply Row.cons row1_2_4x5
  apply Row.cons row1_2_5x1
  apply Row.cons row1_2_5x2
  apply Row.cons row1_2_5x3
  apply Row.cons row1_2_5x4
  apply Row.cons row1_2_6x1
  apply Row.cons row1_2_6x2
  apply Row.cons row1_2_6x3
  apply Row.cons row1_2_8x1
  apply Row.cons row1_2_8x2
  apply Row.cons row1_2_9x1
  apply Row.cons row1_2_9x2
  apply Row.cons row1_3_11x1
  apply Row.cons row1_3_11x2
  apply Row.cons row1_3_12x1
  apply Row.cons row1_3_13x1
  apply Row.cons row1_3_16x1
  apply Row.cons row1_3_18x1
  apply Row.cons row1_3_19x1
  apply Row.cons row1_3_22x1
  apply Row.cons row1_3_5x1
  apply Row.cons row1_3_5x2
  apply Row.cons row1_3_5x3
  apply Row.cons row1_3_5x4
  apply Row.cons row1_3_7x1
  apply Row.cons row1_3_7x2
  apply Row.cons row1_3_7x3
  apply Row.cons row1_3_8x1
  apply Row.cons row1_3_8x2
  apply Row.cons row1_3_9x1
  apply Row.cons row1_3_9x2
  apply Row.cons row1_4_10x1
  apply Row.cons row1_4_10x2
  apply Row.cons row1_4_12x1
  apply Row.cons row1_4_13x1
  apply Row.cons row1_4_15x1
  apply Row.cons row1_4_17x1
  apply Row.cons row1_4_19x1
  apply Row.cons row1_4_20x1
  apply Row.cons row1_4_21x1
  apply Row.cons row1_4_22x1
  apply Row.cons row1_4_6x1
  apply Row.cons row1_4_6x2
  apply Row.cons row1_4_6x3
  apply Row.cons row1_4_7x1
  apply Row.cons row1_4_7x2
  apply Row.cons row1_4_7x3
  apply Row.cons row1_4_8x1
  apply Row.cons row1_4_8x2
  apply Row.cons row1_5_10x1
  apply Row.cons row1_5_10x2
  apply Row.cons row1_5_11x1
  apply Row.cons row1_5_11x2
  apply Row.cons row1_5_13x1
  apply Row.cons row1_5_14x1
  apply Row.cons row1_5_17x1
  apply Row.cons row1_5_19x1
  apply Row.cons row1_5_20x1
  apply Row.cons row1_5_9x1
  apply Row.cons row1_5_9x2
  apply Row.cons row1_6_12x1
  apply Row.cons row1_6_16x1
  apply Row.cons row1_6_17x1
  apply Row.cons row1_6_18x1
  apply Row.cons row1_6_19x1
  apply Row.cons row1_6_22x1
  apply Row.cons row1_6_8x1
  apply Row.cons row1_6_8x2
  apply Row.cons row1_6_9x1
  apply Row.cons row1_6_9x2
  apply Row.cons row1_7_10x1
  apply Row.cons row1_7_10x2
  apply Row.cons row1_7_11x1
  apply Row.cons row1_7_11x2
  apply Row.cons row1_7_16x1
  apply Row.cons row1_7_17x1
  apply Row.cons row1_7_21x1
  apply Row.cons row1_7_9x1
  apply Row.cons row1_7_9x2
  apply Row.cons row1_8_11x1
  apply Row.cons row1_8_11x2
  apply Row.cons row1_8_12x1
  apply Row.cons row1_8_18x1
  apply Row.cons row1_9_11x1
  apply Row.cons row1_9_11x2
  apply Row.cons row1_9_13x1
  apply Row.cons row1_9_14x1
  apply Row.cons row1_9_15x1
  apply Row.cons row1_9_17x1
  apply Row.cons row1_9_18x1
  apply Row.cons row2_10_15x1
  apply Row.cons row2_11_14x1
  apply Row.cons row2_3_10x1
  apply Row.cons row2_3_10x2
  apply Row.cons row2_3_11x1
  apply Row.cons row2_3_11x2
  apply Row.cons row2_3_12x1
  apply Row.cons row2_3_13x1
  apply Row.cons row2_3_14x1
  apply Row.cons row2_3_15x1
  apply Row.cons row2_3_16x1
  apply Row.cons row2_3_17x1
  apply Row.cons row2_3_20x1
  apply Row.cons row2_3_6x1
  apply Row.cons row2_3_6x2
  apply Row.cons row2_3_6x3
  apply Row.cons row2_3_7x1
  apply Row.cons row2_3_7x2
  apply Row.cons row2_3_7x3
  apply Row.cons row2_3_8x1
  apply Row.cons row2_3_8x2
  apply Row.cons row2_3_9x1
  apply Row.cons row2_3_9x2
  apply Row.cons row2_4_13x1
  apply Row.cons row2_4_17x1
  apply Row.cons row2_4_21x1
  apply Row.cons row2_4_7x1
  apply Row.cons row2_4_7x2
  apply Row.cons row2_4_7x3
  apply Row.cons row2_4_9x1
  apply Row.cons row2_4_9x2
  apply Row.cons row2_5_10x1
  apply Row.cons row2_5_10x2
  apply Row.cons row2_5_11x1
  apply Row.cons row2_5_11x2
  apply Row.cons row2_5_13x1
  apply Row.cons row2_5_16x1
  apply Row.cons row2_5_17x1
  apply Row.cons row2_5_18x1
  apply Row.cons row2_5_19x1
  apply Row.cons row2_5_21x1
  apply Row.cons row2_5_8x1
  apply Row.cons row2_5_8x2
  apply Row.cons row2_6_11x1
  apply Row.cons row2_6_11x2
  apply Row.cons row2_6_15x1
  apply Row.cons row2_6_17x1
  apply Row.cons row2_6_21x1
  apply Row.cons row2_6_9x1
  apply Row.cons row2_6_9x2
  apply Row.cons row2_7_10x1
  apply Row.cons row2_7_10x2
  apply Row.cons row2_7_11x1
  apply Row.cons row2_7_11x2
  apply Row.cons row2_7_14x1
  apply Row.cons row2_7_16x1
  apply Row.cons row2_7_18x1
  apply Row.cons row2_7_20x1
  apply Row.cons row2_8_15x1
  apply Row.cons row2_8_17x1
  apply Row.cons row2_8_21x1
  apply Row.cons row2_9_12x1
  apply Row.cons row2_9_15x1
  apply Row.cons row2_9_19x1
  apply Row.cons row3_10_16x1
  apply Row.cons row3_10_17x1
  apply Row.cons row3_11_15x1
  apply Row.cons row3_4_10x1
  apply Row.cons row3_4_10x2
  apply Row.cons row3_4_12x1
  apply Row.cons row3_4_13x1
  apply Row.cons row3_4_14x1
  apply Row.cons row3_4_15x1
  apply Row.cons row3_4_16x1
  apply Row.cons row3_4_17x1
  apply Row.cons row3_4_18x1
  apply Row.cons row3_4_20x1
  apply Row.cons row3_4_22x1
  apply Row.cons row3_4_8x1
  apply Row.cons row3_4_8x2
  apply Row.cons row3_4_9x1
  apply Row.cons row3_4_9x2
  apply Row.cons row3_5_10x1
  apply Row.cons row3_5_10x2
  apply Row.cons row3_5_11x1
  apply Row.cons row3_5_11x2
  apply Row.cons row3_5_12x1
  apply Row.cons row3_5_15x1
  apply Row.cons row3_5_17x1
  apply Row.cons row3_5_19x1
  apply Row.cons row3_5_21x1
  apply Row.cons row3_5_9x1
  apply Row.cons row3_5_9x2
  apply Row.cons row3_6_11x1
  apply Row.cons row3_6_11x2
  apply Row.cons row3_6_13x1
  apply Row.cons row3_6_14x1
  apply Row.cons row3_6_16x1
  apply Row.cons row3_6_19x1
  apply Row.cons row3_6_20x1
  apply Row.cons row3_7_11x1
  apply Row.cons row3_7_11x2
  apply Row.cons row3_7_12x1
  apply Row.cons row3_7_13x1
  apply Row.cons row3_7_15x1
  apply Row.cons row3_7_19x1
  apply Row.cons row3_7_20x1
  apply Row.cons row3_7_21x1
  apply Row.cons row3_7_22x1
  apply Row.cons row3_8_12x1
  apply Row.cons row3_8_16x1
  apply Row.cons row3_8_20x1
  apply Row.cons row3_8_21x1
  apply Row.cons row3_9_13x1
  apply Row.cons row3_9_14x1
  apply Row.cons row3_9_16x1
  apply Row.cons row3_9_17x1
  apply Row.cons row4_10_15x1
  apply Row.cons row4_5_10x1
  apply Row.cons row4_5_10x2
  apply Row.cons row4_5_11x1
  apply Row.cons row4_5_11x2
  apply Row.cons row4_5_12x1
  apply Row.cons row4_5_13x1
  apply Row.cons row4_5_14x1
  apply Row.cons row4_5_15x1
  apply Row.cons row4_5_16x1
  apply Row.cons row4_5_18x1
  apply Row.cons row4_5_19x1
  apply Row.cons row4_5_20x1
  apply Row.cons row4_5_21x1
  apply Row.cons row4_5_22x1
  apply Row.cons row4_6_13x1
  apply Row.cons row4_6_15x1
  apply Row.cons row4_6_17x1
  apply Row.cons row4_6_19x1
  apply Row.cons row4_7_12x1
  apply Row.cons row4_7_14x1
  apply Row.cons row4_7_16x1
  apply Row.cons row4_7_17x1
  apply Row.cons row4_7_19x1
  apply Row.cons row4_7_21x1
  apply Row.cons row4_7_22x1
  apply Row.cons row4_8_13x1
  apply Row.cons row4_8_15x1
  apply Row.cons row4_8_21x1
  apply Row.cons row4_9_14x1
  apply Row.cons row4_9_15x1
  apply Row.cons row4_9_18x1
  apply Row.cons row5_10_17x1
  apply Row.cons row5_13_22x1
  apply Row.cons row5_6_12x1
  apply Row.cons row5_6_13x1
  apply Row.cons row5_6_14x1
  apply Row.cons row5_6_15x1
  apply Row.cons row5_6_16x1
  apply Row.cons row5_6_17x1
  apply Row.cons row5_6_18x1
  apply Row.cons row5_6_19x1
  apply Row.cons row5_6_20x1
  apply Row.cons row5_7_13x1
  apply Row.cons row5_7_16x1
  apply Row.cons row5_7_17x1
  apply Row.cons row5_7_18x1
  apply Row.cons row5_7_19x1
  apply Row.cons row5_7_20x1
  apply Row.cons row5_8_14x1
  apply Row.cons row5_8_17x1
  apply Row.cons row5_8_18x1
  apply Row.cons row5_8_20x1
  apply Row.cons row5_9_16x1
  apply Row.cons row5_9_17x1
  apply Row.cons row6_7_15x1
  apply Row.cons row6_7_16x1
  apply Row.cons row6_7_17x1
  apply Row.cons row6_7_18x1
  apply Row.cons row6_7_20x1
  apply Row.cons row6_7_21x1
  apply Row.cons row6_7_22x1
  apply Row.cons row6_8_15x1
  apply Row.cons row6_8_17x1
  apply Row.cons row6_8_19x1
  apply Row.cons row6_9_16x1
  apply Row.cons row7_8_16x1
  apply Row.cons row7_8_19x1
  apply Row.cons row7_9_18x1
  apply Row.cons row10_11_23x1
  apply Row.cons row10_11_24x1
  apply Row.cons row10_11_25x1
  apply Row.cons row10_12_23x1
  apply Row.cons row1_10_12x2
  apply Row.cons row1_10_13x2
  apply Row.cons row1_10_19x1
  apply Row.cons row1_10_23x1
  apply Row.cons row1_10_24x1
  apply Row.cons row1_10_26x1
  apply Row.cons row1_11_14x2
  apply Row.cons row1_11_16x1
  apply Row.cons row1_11_17x1
  apply Row.cons row1_11_19x1
  apply Row.cons row1_11_22x1
  apply Row.cons row1_11_24x1
  apply Row.cons row1_12_16x1
  apply Row.cons row1_12_20x1
  apply Row.cons row1_12_23x1
  apply Row.cons row1_13_15x1
  apply Row.cons row1_13_16x1
  apply Row.cons row1_13_19x1
  apply Row.cons row1_13_21x1
  apply Row.cons row1_14_16x1
  apply Row.cons row1_14_17x1
  apply Row.cons row1_2_13x2
  apply Row.cons row1_2_14x2
  apply Row.cons row1_2_24x1
  apply Row.cons row1_2_25x1
  apply Row.cons row1_2_27x1
  apply Row.cons row1_2_28x1
  apply Row.cons row1_2_29x1
  apply Row.cons row1_2_4x6
  apply Row.cons row1_2_4x7
  apply Row.cons row1_2_5x5
  apply Row.cons row1_2_6x4
  apply Row.cons row1_2_8x3
  apply Row.cons row1_2_9x3
  apply Row.cons row1_3_12x2
  apply Row.cons row1_3_13x2
  apply Row.cons row1_3_23x1
  apply Row.cons row1_3_24x1
  apply Row.cons row1_3_25x1
  apply Row.cons row1_3_27x1
  apply Row.cons row1_3_5x5
  apply Row.cons row1_3_7x4
  apply Row.cons row1_3_8x3
  apply Row.cons row1_3_9x3
  apply Row.cons row1_4_12x2
  apply Row.cons row1_4_13x2
  apply Row.cons row1_4_24x1
  apply Row.cons row1_4_26x1
  apply Row.cons row1_4_28x1
  apply Row.cons row1_4_29x1
  apply Row.cons row1_4_6x4
  apply Row.cons row1_4_7x4
  apply Row.cons row1_4_8x3
  apply Row.cons row1_5_13x2
  apply Row.cons row1_5_14x2
  apply Row.cons row1_5_24x1
  apply Row.cons row1_5_25x1
  apply Row.cons row1_5_27x1
  apply Row.cons row1_5_28x1
  apply Row.cons row1_5_29x1
  apply Row.cons row1_5_9x3
  apply Row.cons row1_6_12x2
  apply Row.cons row1_6_26x1
  apply Row.cons row1_6_27x1
  apply Row.cons row1_6_29x1
  apply Row.cons row1_6_8x3
  apply Row.cons row1_6_9x3
  apply Row.cons row1_7_23x1
  apply Row.cons row1_7_25x1
  apply Row.cons row1_7_28x1
  apply Row.cons row1_7_9x3
  apply Row.cons row1_8_12x2
  apply Row.cons row1_8_23x1
  apply Row.cons row1_8_25x1
  apply Row.cons row1_8_27x1
  apply Row.cons row1_8_28x1
  apply Row.cons row1_9_13x2
  apply Row.cons row1_9_14x2
  apply Row.cons row1_9_20x1
  apply Row.cons row1_9_21x1
  apply Row.cons row1_9_24x1
  apply Row.cons row1_9_29x1
  apply Row.cons row2_10_23x1
  apply Row.cons row2_10_27x1
  apply Row.cons row2_11_14x2
  apply Row.cons row2_11_16x1
  apply Row.cons row2_11_18x1
  apply Row.cons row2_11_22x1
  apply Row.cons row2_12_17x1
  apply Row.cons row2_12_19x1
  apply Row.cons row2_12_21x1
  apply Row.cons row2_12_23x1
  apply Row.cons row2_13_17x1
  apply Row.cons row2_13_18x1
  apply Row.cons row2_13_20x1
  apply Row.cons row2_14_17x1
  apply Row.cons row2_3_12x2
  apply Row.cons row2_3_13x2
  apply Row.cons row2_3_14x2
  apply Row.cons row2_3_18x1
  apply Row.cons row2_3_23x1
  apply Row.cons row2_3_27x1
  apply Row.cons row2_3_29x1
  apply Row.cons row2_3_6x4
  apply Row.cons row2_3_7x4
  apply Row.cons row2_3_8x3
  apply Row.cons row2_3_9x3
  apply Row.cons row2_4_13x2
  apply Row.cons row2_4_27x1
  apply Row.cons row2_4_29x1
  apply Row.cons row2_4_7x4
  apply Row.cons row2_4_9x3
  apply Row.cons row2_5_13x2
  apply Row.cons row2_5_23x1
  apply Row.cons row2_5_24x1
  apply Row.cons row2_5_25x1
  apply Row.cons row2_5_28x1
  apply Row.cons row2_5_29x1
  apply Row.cons row2_5_8x3
  apply Row.cons row2_6_25x1
  apply Row.cons row2_6_27x1
  apply Row.cons row2_6_9x3
  apply Row.cons row2_7_14x2
  apply Row.cons row2_7_23x1
  apply Row.cons row2_7_24x1
  apply Row.cons row2_8_23x1
  apply Row.cons row2_8_27x1
  apply Row.cons row2_8_29x1
  apply Row.cons row2_9_12x2
  apply Row.cons row2_9_25x1
  apply Row.cons row2_9_26x1
  apply Row.cons row2_9_28x1
  apply Row.cons row2_9_29x1
  apply Row.cons row3_10_18x1
  apply Row.cons row3_10_19x1
  apply Row.cons row3_10_26x1
  apply Row.cons row3_10_27x1
  apply Row.cons row3_11_17x1
  apply Row.cons row3_11_18x1
  apply Row.cons row3_11_22x1
  apply Row.cons row3_11_23x1
  apply Row.cons row3_12_16x1
  apply Row.cons row3_12_19x1
  apply Row.cons row3_12_20x1
  apply Row.cons row3_13_17x1
  apply Row.cons row3_13_19x1
  apply Row.cons row3_14_19x1
  apply Row.cons row3_4_12x2
  apply Row.cons row3_4_13x2
  apply Row.cons row3_4_14x2
  apply Row.cons row3_4_21x1
  apply Row.cons row3_4_23x1
  apply Row.cons row3_4_24x1
  apply Row.cons row3_4_25x1
  apply Row.cons row3_4_26x1
  apply Row.cons row3_4_27x1
  apply Row.cons row3_4_28x1
  apply Row.cons row3_4_8x3
  apply Row.cons row3_4_9x3
  apply Row.cons row3_5_12x2
  apply Row.cons row3_5_23x1
  apply Row.cons row3_5_25x1
  apply Row.cons row3_5_26x1
  apply Row.cons row3_5_27x1
  apply Row.cons row3_5_28x1
  apply Row.cons row3_5_9x3
  apply Row.cons row3_6_13x2
  apply Row.cons row3_6_14x2
  apply Row.cons row3_6_23x1
  apply Row.cons row3_6_25x1
  apply Row.cons row3_7_12x2
  apply Row.cons row3_7_13x2
  apply Row.cons row3_7_23x1
  apply Row.cons row3_7_26x1
  apply Row.cons row3_7_27x1
  apply Row.cons row3_7_28x1
  apply Row.cons row3_8_12x2
  apply Row.cons row3_8_26x1
  apply Row.cons row3_8_27x1
  apply Row.cons row3_8_28x1
  apply Row.cons row3_9_13x2
  apply Row.cons row3_9_14x2
  apply Row.cons row3_9_20x1
  apply Row.cons row3_9_22x1
  apply Row.cons row3_9_28x1
  apply Row.cons row3_9_29x1
  apply Row.cons row4_10_19x1
  apply Row.cons row4_10_25x1
  apply Row.cons row4_10_27x1
  apply Row.cons row4_11_16x1
  apply Row.cons row4_11_20x1
  apply Row.cons row4_11_23x1
  apply Row.cons row4_12_17x1
  apply Row.cons row4_12_19x1
  apply Row.cons row4_12_21x1
  apply Row.cons row4_12_23x1
  apply Row.cons row4_13_19x1
  apply Row.cons row4_13_20x1
  apply Row.cons row4_13_21x1
  apply Row.cons row4_15_22x1
  apply Row.cons row4_5_12x2
  apply Row.cons row4_5_13x2
  apply Row.cons row4_5_14x2
  apply Row.cons row4_5_23x1
  apply Row.cons row4_5_24x1
  apply Row.cons row4_5_25x1
  apply Row.cons row4_5_29x1
  apply Row.cons row4_6_13x2
  apply Row.cons row4_6_27x1
  apply Row.cons row4_7_12x2
  apply Row.cons row4_7_14x2
  apply Row.cons row4_7_24x1
  apply Row.cons row4_7_25x1
  apply Row.cons row4_7_28x1
  apply Row.cons row4_7_29x1
  apply Row.cons row4_8_13x2
  apply Row.cons row4_8_23x1
  apply Row.cons row4_8_25x1
  apply Row.cons row4_8_27x1
  apply Row.cons row4_8_29x1
  apply Row.cons row4_9_14x2
  apply Row.cons row4_9_19x1
  apply Row.cons row4_9_20x1
  apply Row.cons row4_9_21x1
  apply Row.cons row4_9_23x1
  apply Row.cons row4_9_24x1
  apply Row.cons row4_9_27x1
  apply Row.cons row4_9_28x1
  apply Row.cons row5_10_28x1
  apply Row.cons row5_11_19x1
  apply Row.cons row5_11_20x1
  apply Row.cons row5_11_21x1
  apply Row.cons row5_11_23x1
  apply Row.cons row5_11_24x1
  apply Row.cons row5_11_25x1
  apply Row.cons row5_12_18x1
  apply Row.cons row5_12_20x1
  apply Row.cons row5_13_19x1
  apply Row.cons row5_14_22x1
  apply Row.cons row5_6_12x2
  apply Row.cons row5_6_13x2
  apply Row.cons row5_6_14x2
  apply Row.cons row5_6_21x1
  apply Row.cons row5_6_23x1
  apply Row.cons row5_6_26x1
  apply Row.cons row5_6_27x1
  apply Row.cons row5_6_28x1
  apply Row.cons row5_7_13x2
  apply Row.cons row5_7_27x1
  apply Row.cons row5_8_14x2
  apply Row.cons row5_8_24x1
  apply Row.cons row5_8_29x1
  apply Row.cons row5_9_19x1
  apply Row.cons row5_9_21x1
  apply Row.cons row5_9_22x1
  apply Row.cons row5_9_23x1
  apply Row.cons row5_9_28x1
  apply Row.cons row6_10_17x1
  apply Row.cons row6_10_19x1
  apply Row.cons row6_10_27x1
  apply Row.cons row6_11_19x1
  apply Row.cons row6_11_22x1
  apply Row.cons row6_11_23x1
  apply Row.cons row6_13_21x1
  apply Row.cons row6_7_24x1
  apply Row.cons row6_7_25x1
  apply Row.cons row6_7_26x1
  apply Row.cons row6_7_27x1
  apply Row.cons row6_7_29x1
  apply Row.cons row6_9_20x1
  apply Row.cons row6_9_23x1
  apply Row.cons row6_9_25x1
  apply Row.cons row6_9_28x1
  apply Row.cons row6_9_29x1
  apply Row.cons row7_10_18x1
  apply Row.cons row7_10_19x1
  apply Row.cons row7_10_23x1
  apply Row.cons row7_10_24x1
  apply Row.cons row7_11_20x1
  apply Row.cons row7_11_21x1
  apply Row.cons row7_11_22x1
  apply Row.cons row7_11_26x1
  apply Row.cons row7_12_20x1
  apply Row.cons row7_12_21x1
  apply Row.cons row7_13_21x1
  apply Row.cons row7_8_22x1
  apply Row.cons row7_8_23x1
  apply Row.cons row7_8_25x1
  apply Row.cons row7_8_27x1
  apply Row.cons row7_8_28x1
  apply Row.cons row7_9_21x1
  apply Row.cons row7_9_22x1
  apply Row.cons row7_9_24x1
  apply Row.cons row7_9_25x1
  apply Row.cons row7_9_27x1
  apply Row.cons row7_9_28x1
  apply Row.cons row8_10_21x1
  apply Row.cons row8_10_23x1
  apply Row.cons row8_10_27x1
  apply Row.cons row8_11_20x1
  apply Row.cons row8_11_21x1
  apply Row.cons row8_11_22x1
  apply Row.cons row8_11_23x1
  apply Row.cons row8_11_24x1
  apply Row.cons row8_9_20x1
  apply Row.cons row8_9_21x1
  apply Row.cons row8_9_22x1
  apply Row.cons row8_9_23x1
  apply Row.cons row8_9_24x1
  apply Row.cons row8_9_25x1
  apply Row.cons row8_9_26x1
  apply Row.cons row8_9_28x1
  apply Row.cons row9_10_21x1
  apply Row.cons row9_10_22x1
  apply Row.cons row9_10_23x1
  apply Row.cons row9_10_24x1
  apply Row.cons row9_10_25x1
  apply Row.cons row9_11_23x1
  apply Row.cons row9_11_25x1
  apply Row.cons row9_12_22x1
  apply Row.cons row9_12_23x1
  exact Row.nil

end Rudin.Elliptic.Tables
