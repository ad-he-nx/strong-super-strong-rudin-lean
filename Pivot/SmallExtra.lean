module

public import Pivot.SmallExtraLadder
public import Pivot.SmallPoint

@[expose] public section

/-! Curve-side adapter for fixed signed steps. The interval is all
integers from -50 through 50, including negative offsets. -/
set_option autoImplicit false
namespace RudinEC.Quad
open RudinEC.SmallExtra

variable (F : Quad) {m : ℕ}

theorem extraMaskBits_hit (adm : F.admissible m) (bits : List Bool)
    (num : number 1 bits = m) (ts : Tests) {i : ℤ} (lo : -50 ≤ i) (hi : i ≤ 50)
    (hit : IsSquare (F.r^2+i*F.q)) :
    (extraMaskBits F.b F.c F.d F.h bits ts).testBit (i+50).toNat = true := by
  refine intersect_hit (f := testAt F.u F.v F.B F.H bits) (ts := ts)
    (j := (i+50).toNat) (by omega) ?_
  intro t _
  exact testAt_hit F.u F.v F.B F.H bits t lo hi (adm i hit _ t.1.positive bits num)

theorem extraMask_hit (adm : F.admissible m) (ts : Tests) {i : ℤ}
    (lo : -50 ≤ i) (hi : i ≤ 50) (hit : IsSquare (F.r^2+i*F.q)) :
    (extraMask F.b F.c F.d F.h m ts).testBit (i+50).toNat = true := by
  refine byNumber_hit (m := m) (j := (i+50).toNat)
    (fun bits => extraMaskBits F.b F.c F.d F.h bits ts) (by omega) ?_
  exact fun bits num => F.extraMaskBits_hit adm bits num ts lo hi hit

theorem tableMaskBits_hit (adm : F.admissible m) (bits : List Bool)
    (num : number 1 bits = m) (ts : List Table) {i : ℤ} (lo : -50 ≤ i) (hi : i ≤ 50)
    (hit : IsSquare (F.r^2+i*F.q)) :
    (tableMaskBits F.b F.c F.d F.h bits ts).testBit (i+50).toNat = true := by
  refine intersect_hit (f := tableAt F.u F.v F.B F.H bits) (ts := ts)
    (j := (i+50).toNat) (by omega) ?_
  intro t _
  exact tableAt_hit F.u F.v F.B F.H bits t lo hi (adm i hit _ t.firstQR.positive bits num)

theorem tableMask_hit (adm : F.admissible m) (ts : List Table) {i : ℤ}
    (lo : -50 ≤ i) (hi : i ≤ 50) (hit : IsSquare (F.r^2+i*F.q)) :
    (tableMask F.b F.c F.d F.h m ts).testBit (i+50).toNat = true := by
  refine byNumber_hit (m := m) (j := (i+50).toNat)
    (fun bits => tableMaskBits F.b F.c F.d F.h bits ts) (by omega) ?_
  exact fun bits num => F.tableMaskBits_hit adm bits num ts lo hi hit

end RudinEC.Quad
