module

/- Adapted from Evan Sinclair Smith, Pivot.SmallWideGroup273. The residue lists here cover inclusive window endpoints. -/

public import Rudin.Plus.Tables
public import Rudin.Plus.Sieve

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option maxRecDepth 32000
namespace RudinSmall.Plus.Early
open RudinEC RudinEC.SpanExtra RudinEC.SpanExtra.Shared

theorem signs1659 : SignData.shapeSignsWith 7 28 39 [3, 7, 11, 13] = true := by decide +kernel

theorem pair1659 : SmallSat.pairCheck 7 28 39 0 = true := by decide +kernel

theorem height1659 : WideHeight 7 28 39 78 :=
  wideHeight (rounds := 0) (L := 1147) (j := 5) (by decide +kernel) signs1659 pair1659
    (by decide +kernel) (by unfold Quad.floorTest; decide +kernel) (by decide +kernel)

noncomputable def matrix1659 : List (List (List Table)) := [
  [
    [t463, t373, t457, t487, t379],
    [t467, t383, t431, t463],
    [t421, t349, t443, t431],
    [t431, t449, t347, t379],
    [t463, t353, t467, t461],
    [t463, t421, t439, t359],
    [t449, t439, t463, t317],
    [t433, t401, t383, t439],
    [t463, t367, t313, t331],
    [t443, t313, t347, t337],
    [t433, t439, t409, t313],
    [t353, t367, t461, t397],
    [t401, t347, t373, t389],
    [t421, t467, t383, t347],
    [t457, t467, t347, t397],
    [t419, t359, t461, t379],
    [t449, t367, t421, t479],
    [t461, t353, t479, t311],
    [t397, t373, t337, t457],
    [t457, t359, t313, t421],
    [t421, t373, t431, t317],
    [t439, t313, t317, t311],
    [t359, t397, t373, t367],
    [t379, t401, t347, t389],
    [t419, t467, t439, t367],
    [t419, t383, t401, t421],
    [t463, t467, t379, t317],
    [t431, t379, t349, t449],
    [t467, t383, t433, t401],
    [t397, t353, t487, t409],
    [t419, t431, t463, t331],
    [t443, t467, t487, t331],
    [t487, t337, t331, t359],
    [t353, t467, t347, t349],
    [t461, t313, t449, t409],
    [t349, t359, t401, t449],
    [t359, t433, t443, t397],
    [t467, t313, t487, t359]],
  [
    [t431, t317, t359, t331],
    [t449, t457, t347, t421],
    [t463, t379, t409, t383],
    [t389, t383, t457, t337],
    [t401, t373, t349, t311],
    [t401, t359, t313, t389],
    [t389, t347, t401, t409],
    [t431, t449, t383, t353],
    [t487, t337, t449, t467],
    [t433, t467, t419, t373],
    [t421, t317, t461, t487],
    [t347, t367, t317, t401],
    [t349, t359, t353, t331],
    [t433, t431, t347, t367],
    [t461, t419, t367, t383],
    [t449, t317, t389, t467],
    [t433, t409, t337, t457],
    [t349, t359, t313, t317],
    [t419, t311, t389],
    [t449, t421, t461],
    [t461, t409, t401, t433],
    [t419, t439, t461, t317],
    [t353, t337, t367, t457],
    [t367, t353, t383, t389],
    [t449, t439, t337, t379],
    [t349, t467, t457, t373],
    [t419, t439, t421],
    [t383, t347, t433, t401],
    [t419, t457, t467, t373],
    [t383, t389, t433, t397],
    [t449, t331, t397, t379],
    [t461, t409, t431, t383],
    [t431, t383, t353, t443],
    [t461, t373, t431, t383],
    [t379, t347, t421, t317],
    [t379, t389, t449, t433],
    [t419, t337, t421, t353],
    [t461, t467, t373, t349]]]

theorem checked1659 : wideTest 812123265686261514460290022829671411049301580734950714017371080073462810322643 7 28 39 78 matrix1659 = true := by decide +kernel

theorem core1659 : WideCore 7 28 39 :=
  wide_core (by decide) (by decide) (by decide) (by decide) height1659 checked1659


theorem signs1660 : SignData.shapeSignsWith 7 29 38 [3, 7, 11, 19, 29, 31] = true := by decide +kernel

theorem pair1660 : SmallSat.pairCheck 7 29 38 0 = true := by decide +kernel

theorem height1660 : WideHeight 7 29 38 62 :=
  wideHeight (rounds := 0) (L := 1764) (j := 5) (by decide +kernel) signs1660 pair1660
    (by decide +kernel) (by unfold Quad.floorTest; decide +kernel) (by decide +kernel)

noncomputable def matrix1660 : List (List (List Table)) := [
  [
    [t373, t367, t347, t359, t317],
    [t439, t443, t373, t433],
    [t449, t373, t379, t409],
    [t463, t359, t331, t313],
    [t479, t487, t439, t373],
    [t463, t439, t313, t419],
    [t467, t479, t331, t431],
    [t353, t317, t337, t409],
    [t409, t331, t389, t443],
    [t463, t353, t347, t313],
    [t487, t383, t331, t337],
    [t431, t461, t479, t337],
    [t431, t457, t449, t353],
    [t443, t317, t401, t463],
    [t461, t311, t353, t439],
    [t359, t479, t313, t337],
    [t457, t331, t479, t397],
    [t463, t317, t353, t431],
    [t443, t359, t311, t389],
    [t373, t379, t367, t401],
    [t467, t349, t433, t353],
    [t449, t353, t487, t397],
    [t373, t467, t421, t487],
    [t313, t439, t373, t349],
    [t463, t373, t397, t353],
    [t383, t311, t461, t331],
    [t431, t449, t487, t331],
    [t449, t463, t349, t409],
    [t409, t353, t349, t313],
    [t431, t457, t367, t379]],
  [
    [t431, t457, t401, t383, t311],
    [t317, t431, t311, t421],
    [t449, t353, t367, t373],
    [t433, t457, t311, t347],
    [t463, t457, t311, t379],
    [t479, t397, t487],
    [t349, t439, t359, t419],
    [t421, t349, t313, t397],
    [t349, t467, t419, t311],
    [t373, t409, t313, t461],
    [t373, t431, t353, t389],
    [t449, t421, t487, t433],
    [t331, t389, t317, t401],
    [t421, t439, t457, t347],
    [t449, t311, t373, t367],
    [t457, t373, t463, t439],
    [t367, t449, t337, t359],
    [t463, t479, t461, t311],
    [t401, t467, t461],
    [t353, t439, t461, t443],
    [t311, t379, t419, t449],
    [t379, t367, t317, t401],
    [t331, t353, t373, t487],
    [t487, t379, t331, t419],
    [t401, t313, t367, t439],
    [t449, t461, t409, t359],
    [t317, t373, t349, t353],
    [t467, t331, t409, t419],
    [t421, t331, t457, t487],
    [t433, t311, t359, t467]]]

theorem checked1660 : wideTest 812123265686261514460290022829671411049301580734950714017371080073462810322643 7 29 38 62 matrix1660 = true := by decide +kernel

theorem core1660 : WideCore 7 29 38 :=
  wide_core (by decide) (by decide) (by decide) (by decide) height1660 checked1660


theorem signs1661 : SignData.shapeSignsWith 7 29 39 [3, 5, 7, 11, 13, 29] = true := by decide +kernel

theorem pair1661 : SmallSat.pairCheck 7 29 39 0 = true := by decide +kernel

theorem height1661 : WideHeight 7 29 39 51 :=
  wideHeight (rounds := 0) (L := 2555) (j := 5) (by decide +kernel) signs1661 pair1661
    (by decide +kernel) (by unfold Quad.floorTest; decide +kernel) (by decide +kernel)

noncomputable def matrix1661 : List (List (List Table)) := [
  [
    [t479, t347, t439, t383],
    [t431, t349, t419, t439],
    [t397, t353, t461, t317],
    [t457, t373, t467, t317],
    [t347, t331, t313, t337],
    [t457, t367, t313, t421],
    [t487, t337, t433, t367],
    [t373, t311, t421, t367],
    [t463, t421, t311, t337],
    [t397, t347, t359, t331],
    [t479, t353, t439, t397],
    [t359, t373, t331, t463],
    [t347, t401, t313, t449],
    [t353, t457, t367, t463],
    [t421, t347, t331, t367],
    [t431, t419, t409, t449],
    [t397, t443, t421, t347],
    [t449, t311, t419, t331],
    [t479, t383, t443, t337],
    [t479, t379, t373, t337],
    [t389, t337, t463, t479],
    [t367, t433, t439, t409],
    [t349, t409, t461, t367],
    [t397, t449, t353, t349],
    [t421, t467, t331, t337]],
  [
    [t463, t331, t317, t443],
    [t383, t317, t397],
    [t439, t463, t311, t461],
    [t463, t311, t383, t457],
    [t367, t389, t409],
    [t401, t421, t331, t347],
    [t401, t317, t457, t367],
    [t421, t487, t353, t397],
    [t367, t389, t359, t353],
    [t367, t431, t311, t443],
    [t419, t409, t373, t311],
    [t433, t457, t383, t347],
    [t457, t331, t443, t337],
    [t439, t317, t409, t337],
    [t463, t311, t389, t401],
    [t457, t311, t347, t373],
    [t479, t487, t439, t311],
    [t479, t397, t331, t421],
    [t467, t443, t397, t433],
    [t467, t443, t349, t463],
    [t379, t439, t409, t431],
    [t443, t379, t479, t419],
    [t383, t439, t401],
    [t467, t317, t487, t353],
    [t433, t479, t379, t367]]]

theorem checked1661 : wideTest 812123265686261514460290022829671411049301580734950714017371080073462810322643 7 29 39 51 matrix1661 = true := by decide +kernel

theorem core1661 : WideCore 7 29 39 :=
  wide_core (by decide) (by decide) (by decide) (by decide) height1661 checked1661


theorem signs1662 : SignData.shapeSignsWith 7 30 38 [3, 5, 7, 19, 23, 31] = true := by decide +kernel

theorem pair1662 : SmallSat.pairCheck 7 30 38 0 = true := by decide +kernel

theorem height1662 : WideHeight 7 30 38 52 :=
  wideHeight (rounds := 0) (L := 2517) (j := 5) (by decide +kernel) signs1662 pair1662
    (by decide +kernel) (by unfold Quad.floorTest; decide +kernel) (by decide +kernel)

noncomputable def matrix1662 : List (List (List Table)) := [
  [
    [t353, t311, t401, t367],
    [t449, t373, t397, t461],
    [t433, t421, t313, t359],
    [t383, t367, t457, t311],
    [t443, t479, t421, t313],
    [t449, t347, t421, t367],
    [t331, t311, t479, t443],
    [t367, t461, t379, t479],
    [t433, t419, t457, t379],
    [t409, t337, t317, t457],
    [t433, t431, t359, t383],
    [t431, t457, t317, t433],
    [t443, t449, t349, t331],
    [t383, t461, t397, t331],
    [t379, t389, t373, t367],
    [t443, t379, t431, t311],
    [t401, t337, t353, t443],
    [t331, t379, t347, t313],
    [t347, t419, t353, t373],
    [t449, t443, t311, t331],
    [t337, t349, t421, t389],
    [t449, t353, t389, t421],
    [t337, t397, t467, t353],
    [t487, t359, t383, t389],
    [t383, t463, t317, t379]],
  [
    [t461, t389, t439, t337],
    [t379, t311, t467, t317],
    [t479, t367, t431, t317],
    [t401, t317, t461, t397],
    [t461, t317, t457],
    [t373, t347, t449, t331],
    [t373, t367, t379, t359],
    [t353, t401, t397, t359],
    [t457, t373, t379, t383],
    [t373, t383, t347, t317],
    [t457, t311, t313, t359],
    [t389, t461, t311, t317],
    [t433, t353, t337, t317],
    [t479, t347, t337, t433],
    [t433, t457, t313, t317],
    [t461, t373, t439, t337],
    [t487, t359, t443, t467],
    [t389, t349, t379, t367],
    [t383, t317, t359, t337],
    [t431, t311, t433, t457],
    [t479, t487, t349, t367],
    [t383, t467, t421, t389],
    [t461, t421, t383, t467],
    [t367, t439, t487, t359],
    [t449, t359, t397, t479]]]

theorem checked1662 : wideTest 812123265686261514460290022829671411049301580734950714017371080073462810322643 7 30 38 52 matrix1662 = true := by decide +kernel

theorem core1662 : WideCore 7 30 38 :=
  wide_core (by decide) (by decide) (by decide) (by decide) height1662 checked1662


theorem signs1663 : SignData.shapeSignsWith 7 30 39 [3, 5, 7, 13, 23] = true := by decide +kernel

theorem pair1663 : SmallSat.pairCheck 7 30 39 0 = true := by decide +kernel

theorem height1663 : WideHeight 7 30 39 58 :=
  wideHeight (rounds := 0) (L := 2032) (j := 5) (by decide +kernel) signs1663 pair1663
    (by decide +kernel) (by unfold Quad.floorTest; decide +kernel) (by decide +kernel)

noncomputable def matrix1663 : List (List (List Table)) := [
  [
    [t397, t373, t461, t383],
    [t443, t401, t367, t337],
    [t463, t313, t379, t383],
    [t431, t479, t449, t487],
    [t467, t337, t367, t419],
    [t449, t463, t379, t439],
    [t379, t349, t347, t421],
    [t359, t449, t379, t367],
    [t353, t421, t367, t311],
    [t443, t347, t467, t311],
    [t463, t353, t331, t467],
    [t449, t331, t461, t443],
    [t463, t337, t389, t419],
    [t461, t409, t457, t347],
    [t443, t353, t331, t401],
    [t431, t347, t331, t367],
    [t487, t331, t379, t443],
    [t463, t487, t337, t373],
    [t397, t331, t383, t409],
    [t487, t479, t421, t397],
    [t463, t389, t367, t487],
    [t401, t367, t433, t313],
    [t479, t457, t317, t401],
    [t449, t337, t347, t367],
    [t359, t353, t439, t389],
    [t449, t457, t463, t401],
    [t479, t383, t311, t313],
    [t463, t383, t433, t467]],
  [
    [t359, t383, t389, t331],
    [t311, t359, t367, t419],
    [t449, t349, t461, t331],
    [t449, t347, t431, t359],
    [t479, t317, t331, t433],
    [t449, t347, t487, t379],
    [t487, t347, t311, t379],
    [t353, t457, t467, t389],
    [t467, t409, t311, t359],
    [t311, t349, t433, t397],
    [t401, t359, t421, t433],
    [t449, t353, t421],
    [t419, t487, t433, t443],
    [t431, t313, t349, t359],
    [t311, t367, t431, t461],
    [t389, t397, t313, t353],
    [t397, t421, t409, t433],
    [t461, t419, t443, t379],
    [t449, t379, t347, t389],
    [t449, t443, t373, t379],
    [t419, t463, t389, t461],
    [t367, t313, t379, t331],
    [t311, t347, t337, t461],
    [t347, t383, t397, t313],
    [t353, t433, t401],
    [t419, t359, t337, t383],
    [t443, t347, t353, t401],
    [t311, t431, t419, t331]]]

theorem checked1663 : wideTest 812123265686261514460290022829671411049301580734950714017371080073462810322643 7 30 39 58 matrix1663 = true := by decide +kernel

theorem core1663 : WideCore 7 30 39 :=
  wide_core (by decide) (by decide) (by decide) (by decide) height1663 checked1663


theorem signs1664 : SignData.shapeSignsWith 7 31 39 [3, 7, 13, 31] = true := by decide +kernel

theorem pair1664 : SmallSat.pairCheck 7 31 39 0 = true := by decide +kernel

theorem height1664 : WideHeight 7 31 39 57 :=
  wideHeight (rounds := 0) (L := 2123) (j := 5) (by decide +kernel) signs1664 pair1664
    (by decide +kernel) (by unfold Quad.floorTest; decide +kernel) (by decide +kernel)

noncomputable def matrix1664 : List (List (List Table)) := [
  [
    [t433, t311, t353, t347, t449],
    [t419, t317, t353, t431],
    [t487, t313, t467, t349],
    [t443, t463, t311, t317],
    [t467, t383, t379, t311],
    [t383, t443, t349, t409],
    [t421, t349, t487, t311],
    [t353, t433, t409, t401],
    [t349, t449, t463, t419],
    [t389, t467, t433, t331],
    [t467, t479, t419, t401],
    [t433, t409, t367],
    [t449, t479, t389, t347],
    [t463, t487, t313, t373],
    [t487, t379, t479, t373],
    [t389, t311, t317, t461],
    [t467, t367, t463, t359],
    [t389, t367, t479, t317],
    [t383, t349, t359, t401],
    [t439, t383, t349, t419],
    [t409, t487, t389, t449],
    [t389, t349, t461, t463],
    [t409, t433, t349, t317],
    [t449, t379, t373, t313],
    [t463, t347, t373, t439],
    [t397, t431, t463, t353],
    [t461, t457, t409, t379],
    [t467, t419, t379, t349]],
  [
    [t463, t409, t439, t317],
    [t389, t467, t397],
    [t449, t359, t409, t367],
    [t457, t311, t461, t463],
    [t461, t311, t317, t449],
    [t359, t337, t463, t449],
    [t449, t359, t353, t457],
    [t457, t317, t419, t461],
    [t353, t379, t347, t467],
    [t317, t349, t443, t421],
    [t419, t433, t347, t349],
    [t467, t367, t389, t347],
    [t317, t457, t389, t313],
    [t487, t349, t419, t421],
    [t317, t457, t461, t367],
    [t359, t337, t409, t457],
    [t379, t433, t317, t419],
    [t433, t409, t443, t337],
    [t313, t431, t439, t463],
    [t347, t433, t397, t353],
    [t479, t337, t349, t421],
    [t439, t487, t401, t461],
    [t311, t397, t467, t431],
    [t367, t421, t379, t439],
    [t419, t353, t311, t431],
    [t449, t313, t461, t337],
    [t463, t389, t347],
    [t457, t337, t463, t353]]]

theorem checked1664 : wideTest 812123265686261514460290022829671411049301580734950714017371080073462810322643 7 31 39 57 matrix1664 = true := by decide +kernel

theorem core1664 : WideCore 7 31 39 :=
  wide_core (by decide) (by decide) (by decide) (by decide) height1664 checked1664


theorem signs1665 : SignData.shapeSignsWith 8 9 18 [3, 5] = true := by decide +kernel

theorem pair1665 : SmallSat.pairCheck 8 9 18 0 = true := by decide +kernel

theorem height1665 : WideHeight 8 9 18 56 :=
  wideHeight (rounds := 0) (L := 2132) (j := 5) (by decide +kernel) signs1665 pair1665
    (by decide +kernel) (by unfold Quad.floorTest; decide +kernel) (by decide +kernel)

noncomputable def matrix1665 : List (List (List Table)) := [
  [
    [t463, t401, t347, t419],
    [t467, t479, t313, t401],
    [t449, t487, t379, t401],
    [t421, t397, t367, t349],
    [t463, t443, t397, t457],
    [t379, t349, t373, t467],
    [t467, t373, t431, t383],
    [t337, t331, t383, t311],
    [t463, t419, t317, t431],
    [t449, t383, t311, t373],
    [t433, t379, t397, t419],
    [t449, t349, t457, t313],
    [t337, t373, t467, t379],
    [t383, t487, t421, t401],
    [t487, t433, t463, t317],
    [t449, t397, t379, t439],
    [t389, t449, t463, t457],
    [t467, t431, t389, t337],
    [t443, t367, t317, t397],
    [t433, t379, t367, t449],
    [t431, t443, t383, t313],
    [t389, t379, t373, t463],
    [t463, t317, t349, t431],
    [t443, t373, t353, t467],
    [t463, t311, t383, t449],
    [t487, t313, t419, t431],
    [t419, t421, t389, t383]],
  [
    [t337, t359, t467, t479],
    [t401, t431, t311, t317],
    [t401, t421, t349, t317],
    [t337, t487, t373, t367],
    [t439, t349, t373, t317],
    [t419, t383, t317, t337],
    [t337, t331, t359, t433],
    [t401, t313, t389, t349],
    [t401, t313, t439, t337],
    [t461, t401, t487, t317],
    [t449, t479, t461, t373],
    [t443, t389, t439, t353],
    [t419, t463, t433, t359],
    [t311, t373, t349, t443],
    [t461, t311, t347, t383],
    [t401, t479, t419, t461],
    [t337, t349, t397, t463],
    [t463, t397, t479, t461],
    [t401, t311, t467, t353],
    [t311, t337, t317, t313],
    [t461, t457, t317, t313],
    [t401, t389, t347, t439],
    [t337, t397, t457, t431],
    [t383, t349, t421, t353],
    [t433, t317, t353, t397],
    [t461, t337, t401, t349],
    [t401, t313, t349, t431]],
  [
    [t449, t487, t479, t359],
    [t467, t439, t389, t463],
    [t313, t397, t401, t367],
    [t487, t331, t379, t337],
    [t449, t389, t479, t383],
    [t461, t347, t379, t349],
    [t419, t479, t373, t463],
    [t337, t331, t313, t379],
    [t457, t347, t433, t379],
    [t443, t359, t347, t337],
    [t487, t367, t421, t311],
    [t431, t347, t383, t479],
    [t337, t463, t313, t347],
    [t431, t419, t373, t331],
    [t397, t331, t479, t421],
    [t457, t389, t367, t421],
    [t463, t373, t457, t317],
    [t461, t439, t311, t317],
    [t383, t389, t457, t313],
    [t463, t419, t337, t311],
    [t449, t421, t479, t373],
    [t313, t389, t467, t359],
    [t313, t397, t443, t337],
    [t379, t461, t467, t353],
    [t449, t383, t331, t353],
    [t457, t461, t367, t317],
    [t373, t313, t431, t379]],
  [
    [t479, t421, t317, t313],
    [t389, t479, t433, t421],
    [t379, t313, t347, t349],
    [t443, t383, t433, t389],
    [t317, t349, t439, t367],
    [t463, t457, t449, t431],
    [t347, t383, t353, t463],
    [t449, t409, t347, t317],
    [t487, t311, t383, t317],
    [t419, t383, t313, t367],
    [t347, t389, t379, t409],
    [t419, t421, t431, t347],
    [t467, t367, t337, t353],
    [t379, t331, t313, t353],
    [t379, t353, t401, t349],
    [t383, t409, t433, t457],
    [t487, t379, t433, t347],
    [t449, t367, t397, t409],
    [t389, t467, t359, t367],
    [t431, t317, t461, t449],
    [t419, t443, t331, t373],
    [t419, t313, t421, t433],
    [t419, t337, t431, t397],
    [t379, t419, t347, t367],
    [t443, t353, t313, t383],
    [t457, t311, t331, t367],
    [t479, t373, t349, t367]],
  [
    [t349, t479, t439, t353],
    [t383, t347, t373, t419],
    [t487, t389, t367, t419],
    [t419, t379, t353, t373],
    [t461, t397, t313, t337],
    [t487, t337, t353, t461],
    [t311, t373, t401, t347],
    [t449, t313, t311, t317],
    [t479, t379, t311, t421],
    [t433, t487, t311, t313],
    [t461, t349, t431],
    [t461, t443, t439, t457],
    [t379, t373, t383, t397],
    [t449, t313, t457, t421],
    [t389, t463, t433, t487],
    [t467, t337, t389, t421],
    [t419, t461, t353, t347],
    [t449, t443, t389, t317],
    [t479, t397, t317, t337],
    [t349, t421, t449, t311],
    [t461, t433, t467, t457],
    [t379, t449, t487, t397],
    [t463, t317, t431, t373],
    [t461, t487, t431, t317],
    [t461, t331, t311, t479],
    [t367, t463, t337, t419],
    [t311, t467, t401, t367]],
  [
    [t317, t349, t457, t467],
    [t389, t383, t311, t401],
    [t311, t331, t419, t337],
    [t421, t337, t419, t313],
    [t373, t457, t347],
    [t367, t379, t353],
    [t443, t311, t419, t367],
    [t367, t383, t431],
    [t317, t349, t373, t331],
    [t367, t379, t337],
    [t431, t331, t433],
    [t449, t431, t337, t311],
    [t449, t353, t457, t479],
    [t311, t337, t419, t443],
    [t467, t311, t463, t313],
    [t421, t487, t331, t449],
    [t349, t337, t373, t317],
    [t317, t337, t367, t487],
    [t389, t367, t421, t379],
    [t311, t349, t367],
    [t487, t443, t347],
    [t367, t461, t419, t349],
    [t431, t373, t409, t313],
    [t331, t313, t379, t449],
    [t449, t383, t317],
    [t419, t433, t347, t397],
    [t389, t317, t337, t311]]]

theorem checked1665 : wideTest 812123265686261514460290022829671411049301580734950714017371080073462810322643 8 9 18 56 matrix1665 = true := by decide +kernel

theorem core1665 : WideCore 8 9 18 :=
  wide_core (by decide) (by decide) (by decide) (by decide) height1665 checked1665


theorem signs1666 : SignData.shapeSignsWith 8 9 20 [3, 5, 11] = true := by decide +kernel

theorem pair1666 : SmallSat.pairCheck 8 9 20 0 = true := by decide +kernel

theorem height1666 : WideHeight 8 9 20 64 :=
  wideHeight (rounds := 0) (L := 1672) (j := 5) (by decide +kernel) signs1666 pair1666
    (by decide +kernel) (by unfold Quad.floorTest; decide +kernel) (by decide +kernel)

noncomputable def matrix1666 : List (List (List Table)) := [
  [
    [t439, t397, t353, t379],
    [t311, t347, t389, t433],
    [t373, t397, t443, t311],
    [t421, t313, t397, t359],
    [t463, t397, t331, t311],
    [t337, t353, t373, t409],
    [t367, t401, t389, t311],
    [t419, t463, t439, t349],
    [t419, t313, t331, t359],
    [t383, t443, t347, t439],
    [t487, t419, t463, t313],
    [t463, t359, t479, t419],
    [t463, t331, t347, t449],
    [t367, t457, t409, t397],
    [t373, t331, t311, t457],
    [t463, t409, t349, t367],
    [t409, t373, t349, t359],
    [t373, t479, t347, t367],
    [t389, t439, t359, t353],
    [t349, t397, t409, t379],
    [t467, t349, t311, t383],
    [t449, t337, t359, t317],
    [t457, t467, t449, t409],
    [t457, t479, t379, t331],
    [t347, t431, t389, t479],
    [t419, t373, t359, t313],
    [t419, t457, t467, t389],
    [t443, t331, t367, t409],
    [t367, t401, t313, t349],
    [t439, t431, t317, t409],
    [t457, t401, t349, t359]],
  [
    [t479, t349, t463, t431],
    [t449, t349, t347, t311],
    [t379, t349, t397, t313],
    [t479, t337, t367, t317],
    [t367, t353, t317, t347],
    [t457, t461, t379, t349],
    [t379, t311, t317, t479],
    [t383, t353, t379, t373],
    [t397, t359, t457, t331],
    [t479, t373, t439, t349],
    [t401, t311, t449, t337],
    [t337, t487, t467, t313],
    [t467, t463, t331, t337],
    [t347, t337, t383, t421],
    [t461, t367, t379, t397],
    [t419, t347, t311, t401],
    [t467, t461, t401, t457],
    [t421, t439, t367, t487],
    [t419, t409, t421, t367],
    [t409, t311, t431, t317],
    [t449, t467, t331, t311],
    [t461, t337, t379, t317],
    [t379, t439, t467, t457],
    [t461, t397, t331, t383],
    [t409, t463, t313, t373],
    [t467, t421, t463, t331],
    [t421, t313, t487, t397],
    [t397, t367, t313, t349],
    [t409, t331, t461, t431],
    [t461, t311, t317, t409],
    [t487, t317, t373, t311]],
  [
    [t383, t331, t433, t379],
    [t379, t311, t419, t383],
    [t359, t449, t383, t461],
    [t311, t359, t337, t449],
    [t443, t337, t367, t463],
    [t397, t463, t457, t421],
    [t443, t487, t479, t421],
    [t419, t353, t457, t379],
    [t479, t467, t349, t389],
    [t359, t317, t367, t349],
    [t467, t353, t463, t313],
    [t389, t421, t311, t487],
    [t419, t367, t311, t347],
    [t449, t313, t383, t479],
    [t461, t347, t467, t311],
    [t457, t313, t353, t331],
    [t359, t389, t367, t409],
    [t457, t421, t431, t383],
    [t359, t439, t311, t317],
    [t487, t419, t439, t379],
    [t379, t439, t331, t449],
    [t419, t317, t421, t313],
    [t449, t409, t379, t349],
    [t359, t439, t463, t397],
    [t421, t313, t397, t331],
    [t419, t373, t457, t311],
    [t439, t311, t401, t367],
    [t383, t409, t419, t421],
    [t457, t337, t467, t311],
    [t467, t401, t337, t409],
    [t359, t379, t389, t311]],
  [
    [t433, t419, t383, t317],
    [t463, t401, t479, t383],
    [t401, t347, t359, t419],
    [t353, t379, t383, t461],
    [t353, t461, t337, t317],
    [t313, t401, t431, t463],
    [t373, t409, t367, t383],
    [t373, t349, t409, t487],
    [t353, t409, t311, t461],
    [t311, t367, t419],
    [t317, t421, t367, t383],
    [t347, t479, t337, t311],
    [t479, t409, t349, t313],
    [t487, t463, t331, t367],
    [t457, t443, t331, t421],
    [t379, t311, t313, t337],
    [t439, t317, t397, t461],
    [t383, t457, t317, t313],
    [t439, t373, t347, t487],
    [t479, t383, t373, t347],
    [t457, t419, t389, t383],
    [t383, t347, t313, t421],
    [t353, t317, t421, t373],
    [t353, t347, t409, t373],
    [t383, t463, t397, t331],
    [t439, t353, t401, t463],
    [t311, t389, t401, t373],
    [t337, t379, t311, t367],
    [t379, t467, t337],
    [t379, t373, t337, t349],
    [t463, t421, t313, t457]],
  [
    [t383, t421, t349],
    [t409, t401, t479],
    [t463, t349, t389, t331],
    [t479, t359, t401, t463],
    [t419, t317, t367],
    [t317, t359, t421, t433],
    [t443, t359, t421],
    [t359, t461, t419],
    [t353, t359, t311, t331],
    [t349, t337, t419, t409],
    [t467, t409, t311, t463],
    [t419, t461, t431, t409],
    [t353, t313, t479, t317],
    [t311, t353, t349, t409],
    [t353, t337, t359, t383],
    [t383, t373, t313, t379],
    [t409, t317, t389, t431],
    [t461, t359, t379],
    [t359, t401, t337, t311],
    [t443, t359, t313],
    [t373, t337, t349, t421],
    [t359, t431, t347],
    [t419, t311, t313, t373],
    [t487, t389, t347, t317],
    [t463, t359, t397, t317],
    [t331, t389, t397, t367],
    [t463, t353, t383, t419],
    [t487, t443, t313, t331],
    [t349, t461, t443, t479],
    [t419, t389, t311],
    [t443, t439, t367, t389]]]

theorem checked1666 : wideTest 812123265686261514460290022829671411049301580734950714017371080073462810322643 8 9 20 64 matrix1666 = true := by decide +kernel

theorem core1666 : WideCore 8 9 20 :=
  wide_core (by decide) (by decide) (by decide) (by decide) height1666 checked1666


end RudinSmall.Plus.Early
