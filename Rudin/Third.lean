/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Bits12

@[expose] public section


namespace Rudin.Elliptic.Row.Extension

def portion (x y lo width : ℕ) :=
  let b := update bits12 y [x,0]
  (List.range' lo width).all fun z =>
    b.testBit z || explore 12 bits12 9 (b ||| update bits12 z [y,x,0]) [z,y,x,0]

theorem join {x y lo a b : ℕ} (h : portion x y lo a = true)
    (h' : portion x y (lo+a) b = true) : portion x y lo (a+b) = true := by
  unfold portion at *
  rw [← List.range'_append_1,List.all_append,Bool.and_eq_true]
  exact ⟨h,h'⟩

theorem portion_branch {x y lo w : ℕ} (he : floorHit 12 1 [y,x,0] = lo)
    (hw : pos 12+1-spacing 12 9-lo = w)
    (h : portion x y lo w = true) : branch 12 bits12 x y = true := by
  unfold branch
  rw [show 12-2 = 9+1 by decide,explore]
  rw [he,hw]
  exact h

end Rudin.Elliptic.Row.Extension
