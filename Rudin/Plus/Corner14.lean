module

public import Rudin.Plus.Corner

@[expose] public section

set_option maxRecDepth 26000
set_option maxHeartbeats 50000000
namespace RudinSmall.Plus.Corner
open RudinSmall.Dual (bans)

theorem piece30 : probe bans 102 3 [8, 2, 0] 1033856979448468199616527990783 = true := by decide +kernel
theorem piece42 : probe bans 101 3 [9, 1, 0] 645227975218204005853911056383 = true := by decide +kernel
theorem piece24 : probe bans 105 3 [5, 3, 0] 2625246922458140010793257664511 = true := by decide +kernel
theorem piece19 : probe bans 105 3 [5, 4, 0] 1272619287708028768839568195583 = true := by decide +kernel
theorem piece23 : probe bans 104 3 [6, 3, 0] 1906595730553029411686925720573 = true := by decide +kernel
theorem piece22 : probe bans 103 3 [7, 3, 0] 680887955857577712331750637567 = true := by decide +kernel
theorem piece13 : probe bans 104 3 [6, 5, 0] 317126642913636967629623132159 = true := by decide +kernel

end RudinSmall.Plus.Corner
