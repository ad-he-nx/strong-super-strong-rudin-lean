module

public import Pivot.MiddleColumns

@[expose] public section

/-! M4 rows in paper order. Row 3 uses the capped comparison in
Middle.Short. Every other column uses the interval certificate. -/
set_option autoImplicit false
set_option maxRecDepth 4096
noncomputable section
namespace RudinMiddle

theorem positive1 : Column 3 3 257 5 5 := by
  exact segment 5 12 385 (by decide +kernel)

theorem paired1 : Column 4 3 1610 5 5 := by
  exact segment 3 12 1155 (by decide +kernel)

theorem positive2 : Column 3 3 100 6 8 := by
  refine stitch (b:=7) (segment 7 14 1001 (by decide +kernel)) ?_
  exact segment 13 20 4199 (by decide +kernel)

theorem paired2 : Column 4 3 3000 6 8 := by
  refine stitch (b:=6) (segment 5 14 5005 (by decide +kernel)) ?_
  refine stitch (b:=7) (segment 7 18 17017 (by decide +kernel)) ?_
  exact segment 11 20 46189 (by decide +kernel)

theorem positive4 : Column 3 5 250 6 11 := by
  refine stitch (b:=8) (segment 7 14 1001 (by decide +kernel)) ?_
  refine stitch (b:=10) (segment 17 24 7429 (by decide +kernel)) ?_
  exact segment 23 32 20677 (by decide +kernel)

theorem paired4 : Column 4 5 5300 6 11 := by
  refine stitch (b:=6) (segment 5 14 5005 (by decide +kernel)) ?_
  refine stitch (b:=8) (segment 7 18 17017 (by decide +kernel)) ?_
  refine stitch (b:=10) (segment 13 24 96577 (by decide +kernel)) ?_
  exact segment 19 32 392863 (by decide +kernel)

theorem positive5 : Column 3 7 930 6 11 := by
  refine stitch (b:=6) (segment 7 14 1001 (by decide +kernel)) ?_
  refine stitch (b:=8) (segment 11 18 2431 (by decide +kernel)) ?_
  refine stitch (b:=10) (segment 17 24 7429 (by decide +kernel)) ?_
  exact segment 23 32 20677 (by decide +kernel)

theorem paired5 : Column 4 7 6800 6 11 := by
  refine stitch (b:=6) (segment 5 14 5005 (by decide +kernel)) ?_
  refine stitch (b:=9) (segment 7 18 17017 (by decide +kernel)) ?_
  exact segment 17 30 215441 (by decide +kernel)

theorem positive6 : Column 4 5 600 7 17 := by
  refine stitch (b:=12) (segment 7 18 17017 (by decide +kernel)) ?_
  refine stitch (b:=16) (segment 29 42 1363783 (by decide +kernel)) ?_
  exact segment 43 60 6319667 (by decide +kernel)

theorem paired6 : Column 5 5 59000 7 17 := by
  refine stitch (b:=7) (segment 5 18 85085 (by decide +kernel)) ?_
  refine stitch (b:=10) (segment 7 20 323323 (by decide +kernel)) ?_
  refine stitch (b:=13) (segment 17 32 6678671 (by decide +kernel)) ?_
  refine stitch (b:=15) (segment 29 44 58642669 (by decide +kernel)) ?_
  refine stitch (b:=16) (segment 37 54 162490421 (by decide +kernel)) ?_
  exact segment 41 60 259106347 (by decide +kernel)

theorem positive7 : Column 4 7 11000 7 17 := by
  refine stitch (b:=7) (segment 7 18 17017 (by decide +kernel)) ?_
  refine stitch (b:=10) (segment 11 20 46189 (by decide +kernel)) ?_
  refine stitch (b:=13) (segment 19 32 392863 (by decide +kernel)) ?_
  refine stitch (b:=15) (segment 31 44 2022161 (by decide +kernel)) ?_
  refine stitch (b:=16) (segment 41 54 4391633 (by decide +kernel)) ?_
  exact segment 43 60 6319667 (by decide +kernel)

theorem paired7 : Column 5 7 110000 7 17 := by
  refine stitch (b:=7) (segment 5 18 85085 (by decide +kernel)) ?_
  refine stitch (b:=10) (segment 7 20 323323 (by decide +kernel)) ?_
  refine stitch (b:=16) (segment 17 32 6678671 (by decide +kernel)) ?_
  exact segment 41 60 259106347 (by decide +kernel)

end RudinMiddle
