module

/- Adapted from Evan Sinclair Smith, Pivot.SmallWideGroup268. The residue lists here cover inclusive window endpoints. -/

public import Rudin.Plus.Tables
public import Rudin.Plus.Sieve

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option maxRecDepth 32000
namespace RudinSmall.Plus.Early
open RudinEC RudinEC.SpanExtra RudinEC.SpanExtra.Shared

theorem signs1619 : SignData.shapeSignsWith 7 19 36 [3, 7, 17, 19, 29] = true := by decide +kernel

theorem pair1619 : SmallSat.pairCheck 7 19 36 0 = true := by decide +kernel

theorem height1619 : WideHeight 7 19 36 83 :=
  wideHeight (rounds := 0) (L := 1032) (j := 5) (by decide +kernel) signs1619 pair1619
    (by decide +kernel) (by unfold Quad.floorTest; decide +kernel) (by decide +kernel)

noncomputable def matrix1619 : List (List (List Table)) := [
  [
    [t397, t419, t479, t409, t317, t311],
    [t439, t373, t353, t317],
    [t457, t317, t373, t349],
    [t449, t421, t349, t401],
    [t431, t443, t449, t409],
    [t449, t383, t379, t443],
    [t419, t313, t331, t461],
    [t439, t389, t349, t337],
    [t457, t379, t487, t367],
    [t373, t421, t349, t463],
    [t431, t449, t311, t367],
    [t461, t353, t379, t331],
    [t449, t359, t439, t457],
    [t397, t317, t383, t359],
    [t449, t353, t317, t487],
    [t461, t463, t331, t397],
    [t467, t389, t353, t383],
    [t479, t421, t487, t443],
    [t313, t457, t463, t317],
    [t461, t467, t311, t439],
    [t479, t389, t317, t311],
    [t431, t439, t311, t379],
    [t463, t373, t457, t353],
    [t461, t379, t311, t349],
    [t439, t431, t443, t311],
    [t467, t457, t331, t337],
    [t461, t419, t359, t353],
    [t431, t389, t379, t383],
    [t449, t431, t467, t373],
    [t373, t383, t389, t347],
    [t449, t367, t311, t347],
    [t367, t353, t373, t401],
    [t449, t379, t317, t389],
    [t479, t347, t421, t359],
    [t421, t457, t359, t353],
    [t467, t457, t347, t443],
    [t457, t379, t311, t409],
    [t463, t379, t421, t317],
    [t479, t431, t409, t419],
    [t449, t409, t463, t313],
    [t443, t421, t383, t331]],
  [
    [t409, t311, t353, t349],
    [t431, t467, t373, t487],
    [t397, t347, t353, t311],
    [t449, t353, t397, t383],
    [t389, t313, t401, t439],
    [t397, t379, t431, t347],
    [t461, t449, t353, t313],
    [t383, t467, t479, t487],
    [t443, t457, t349, t383],
    [t479, t359, t433, t421],
    [t421, t373, t337, t379],
    [t397, t331, t383, t457],
    [t449, t331, t347, t313],
    [t463, t443, t359, t337],
    [t383, t397, t389, t419],
    [t463, t457, t367, t373],
    [t419, t367, t313, t463],
    [t359, t373, t347, t383],
    [t431, t379, t311, t419],
    [t421, t431, t397, t463],
    [t353, t337, t419, t467],
    [t449, t397, t467, t383],
    [t467, t317, t373, t331],
    [t353, t421, t311, t443],
    [t367, t379, t487, t409],
    [t389, t311, t409, t337],
    [t443, t353, t311, t401],
    [t409, t433, t373, t389],
    [t359, t421, t353, t389],
    [t457, t331, t389, t379],
    [t401, t359, t347, t311],
    [t383, t331, t479],
    [t461, t379, t409, t347],
    [t419, t317, t479, t433],
    [t409, t317, t347, t349],
    [t439, t349, t383, t389],
    [t397, t431, t383, t479],
    [t373, t311, t439, t383],
    [t383, t317, t347, t331],
    [t449, t409, t463, t313],
    [t373, t359, t419, t479]],
  [
    [t373, t379, t439, t337],
    [t479, t409, t379, t439],
    [t347, t401, t409],
    [t433, t431, t331, t379],
    [t461, t367, t409],
    [t457, t367, t409, t331],
    [t397, t313, t439],
    [t317, t347, t419, t337],
    [t373, t421, t439, t313],
    [t433, t331, t337],
    [t353, t379, t461, t373],
    [t347, t439, t383, t311],
    [t433, t419, t467],
    [t479, t311, t353],
    [t467, t421, t337],
    [t433, t463, t379, t331],
    [t347, t463, t331, t389],
    [t317, t367, t431],
    [t433, t317, t463],
    [t311, t487, t421, t331],
    [t457, t431, t421, t409],
    [t443, t397, t373],
    [t359, t397, t311],
    [t419, t353, t443],
    [t433, t389, t347, t443],
    [t331, t373, t367],
    [t389, t379, t383],
    [t433, t397, t379, t337],
    [t431, t487, t359, t479],
    [t347, t461, t353, t443],
    [t433, t397, t337],
    [t389, t419, t331],
    [t479, t317, t367],
    [t433, t397, t367, t373],
    [t461, t383, t353],
    [t347, t373, t409, t331],
    [t367, t463, t317, t331],
    [t331, t347, t373, t317],
    [t353, t349, t311, t463],
    [t373, t313, t401],
    [t347, t397, t311, t367]]]

theorem checked1619 : wideTest 812123265686261514460290022829671411049301580734950714017371080073462810322643 7 19 36 83 matrix1619 = true := by decide +kernel

theorem core1619 : WideCore 7 19 36 :=
  wide_core (by decide) (by decide) (by decide) (by decide) height1619 checked1619


theorem signs1620 : SignData.shapeSignsWith 7 19 37 [3, 5, 7, 19, 37] = true := by decide +kernel

theorem pair1620 : SmallSat.pairCheck 7 19 37 0 = true := by decide +kernel

theorem height1620 : WideHeight 7 19 37 51 :=
  wideHeight (rounds := 0) (L := 2619) (j := 5) (by decide +kernel) signs1620 pair1620
    (by decide +kernel) (by unfold Quad.floorTest; decide +kernel) (by decide +kernel)

noncomputable def matrix1620 : List (List (List Table)) := [
  [
    [t383, t443, t457, t359],
    [t353, t383, t373, t331],
    [t367, t349, t313, t379],
    [t479, t433, t359, t463],
    [t367, t389, t433, t439],
    [t313, t401, t337, t419],
    [t367, t349, t383, t313],
    [t389, t353, t457, t401],
    [t479, t449, t317, t359],
    [t449, t311, t337, t359],
    [t479, t433, t353, t467],
    [t367, t313, t317, t379],
    [t443, t389, t347, t373],
    [t331, t463, t433, t443],
    [t397, t431, t433, t347],
    [t383, t463, t433, t401],
    [t449, t349, t313, t487],
    [t479, t487, t313, t401],
    [t431, t449, t379, t383],
    [t467, t401, t331, t337],
    [t487, t311, t349, t373],
    [t479, t419, t349, t367],
    [t419, t373, t443, t353],
    [t487, t379, t409, t317],
    [t353, t331, t317, t337]],
  [
    [t373, t397, t317, t331],
    [t419, t367, t397, t457],
    [t347, t433, t373, t349],
    [t389, t367, t383, t443],
    [t421, t439, t479, t337],
    [t433, t383, t419, t331],
    [t337, t419, t331, t433],
    [t349, t379, t359, t467],
    [t467, t331, t359, t337],
    [t379, t311, t457, t347],
    [t409, t479, t379, t439],
    [t487, t367, t311, t467],
    [t449, t331, t463, t439],
    [t389, t373, t409, t419],
    [t449, t347, t331, t433],
    [t443, t347, t419, t337],
    [t443, t311, t373, t379],
    [t487, t467, t421, t389],
    [t433, t337, t389, t359],
    [t409, t313, t443, t449],
    [t479, t389, t397, t337],
    [t487, t433, t373, t421],
    [t347, t409, t331, t317],
    [t419, t409, t337, t487],
    [t431, t373, t421, t389]]]

theorem checked1620 : wideTest 812123265686261514460290022829671411049301580734950714017371080073462810322643 7 19 37 51 matrix1620 = true := by decide +kernel

theorem core1620 : WideCore 7 19 37 :=
  wide_core (by decide) (by decide) (by decide) (by decide) height1620 checked1620


theorem signs1621 : SignData.shapeSignsWith 7 20 28 [3, 5, 7, 13] = true := by decide +kernel

theorem pair1621 : SmallSat.pairCheck 7 20 28 0 = true := by decide +kernel

theorem height1621 : WideHeight 7 20 28 53 :=
  wideHeight (rounds := 0) (L := 2370) (j := 5) (by decide +kernel) signs1621 pair1621
    (by decide +kernel) (by unfold Quad.floorTest; decide +kernel) (by decide +kernel)

noncomputable def matrix1621 : List (List (List Table)) := [
  [
    [t383, t461, t331, t439],
    [t461, t397, t383, t347],
    [t419, t421, t379, t367],
    [t467, t463, t317, t313],
    [t409, t457, t313, t379],
    [t487, t401, t317, t397],
    [t311, t337, t421, t461],
    [t409, t401, t397, t463],
    [t419, t467, t409, t359],
    [t463, t317, t443, t389],
    [t463, t349, t409, t419],
    [t431, t439, t317, t373],
    [t311, t449, t331, t337],
    [t443, t317, t337, t433],
    [t443, t337, t383, t317],
    [t419, t389, t479, t331],
    [t463, t461, t311, t313],
    [t443, t383, t433, t397],
    [t487, t367, t397, t383],
    [t443, t461, t379, t463],
    [t433, t367, t313, t431],
    [t397, t353, t313, t479],
    [t431, t433, t409, t379],
    [t479, t449, t433, t467],
    [t397, t421, t379, t461],
    [t389, t359, t487, t467]],
  [
    [t463, t439, t389, t337],
    [t433, t373, t317, t337],
    [t367, t457, t337, t397],
    [t487, t349, t421, t313],
    [t467, t379, t421, t317],
    [t461, t337, t359, t317],
    [t317, t457, t311, t397],
    [t367, t389, t449, t313],
    [t449, t313, t337, t461],
    [t401, t373, t479, t359],
    [t461, t397, t433, t487],
    [t359, t433, t439, t383],
    [t373, t421, t449, t467],
    [t461, t359, t439, t467],
    [t367, t353, t317, t373],
    [t439, t353, t359, t463],
    [t409, t359, t349, t331],
    [t461, t379, t373, t433],
    [t479, t331, t349, t379],
    [t367, t379, t449, t337],
    [t479, t353, t359, t317],
    [t359, t389, t383, t419],
    [t461, t421, t311, t331],
    [t439, t359, t383, t421],
    [t379, t467, t463, t311],
    [t463, t347, t331, t431]],
  [
    [t479, t359, t431, t313],
    [t479, t311, t349, t389],
    [t389, t353, t349, t439],
    [t367, t311, t463, t373],
    [t313, t431, t317, t383],
    [t463, t317, t461, t337],
    [t461, t397, t457],
    [t359, t367, t419, t313],
    [t373, t337, t487, t397],
    [t433, t349, t389],
    [t359, t487, t463, t313],
    [t331, t311, t317, t353],
    [t311, t317, t379, t337],
    [t313, t353, t401, t337],
    [t439, t359, t467, t317],
    [t367, t311, t313, t431],
    [t389, t457, t449],
    [t479, t449, t467, t397],
    [t367, t431, t457, t353],
    [t449, t419, t383, t313],
    [t463, t467, t367],
    [t461, t313, t431, t331],
    [t487, t409, t337],
    [t349, t313, t317, t337],
    [t479, t331, t379, t367],
    [t449, t313, t467, t331]]]

theorem checked1621 : wideTest 812123265686261514460290022829671411049301580734950714017371080073462810322643 7 20 28 53 matrix1621 = true := by decide +kernel

theorem core1621 : WideCore 7 20 28 :=
  wide_core (by decide) (by decide) (by decide) (by decide) height1621 checked1621


theorem signs1622 : SignData.shapeSignsWith 7 20 30 [3, 5, 7, 13, 23] = true := by decide +kernel

theorem pair1622 : SmallSat.pairCheck 7 20 30 0 = true := by decide +kernel

theorem height1622 : WideHeight 7 20 30 53 :=
  wideHeight (rounds := 0) (L := 2430) (j := 5) (by decide +kernel) signs1622 pair1622
    (by decide +kernel) (by unfold Quad.floorTest; decide +kernel) (by decide +kernel)

noncomputable def matrix1622 : List (List (List Table)) := [
  [
    [t401, t359, t443, t331],
    [t349, t421, t397, t443],
    [t487, t373, t379, t461],
    [t443, t461, t379, t401],
    [t433, t367, t353, t379],
    [t397, t331, t359, t311],
    [t313, t409, t433, t349],
    [t311, t347, t367, t401],
    [t383, t337, t431, t433],
    [t463, t467, t409, t347],
    [t397, t401, t379, t389],
    [t337, t359, t433, t347],
    [t461, t409, t401, t457],
    [t379, t461, t421, t443],
    [t397, t373, t353, t401],
    [t379, t479, t359, t317],
    [t359, t349, t487, t383],
    [t397, t347, t311, t389],
    [t349, t443, t367, t347],
    [t397, t317, t433, t409],
    [t353, t311, t347, t317],
    [t379, t443, t463, t359],
    [t433, t419, t331, t421],
    [t349, t463, t487, t331],
    [t467, t421, t317, t373],
    [t487, t353, t419, t373]],
  [
    [t419, t331, t467, t397],
    [t457, t379, t317, t331],
    [t449, t379, t431, t457],
    [t373, t461, t439, t463],
    [t419, t331, t313, t337],
    [t383, t367, t373, t463],
    [t461, t359, t331, t487],
    [t337, t419, t401, t317],
    [t401, t433, t317, t337],
    [t389, t487, t439, t359],
    [t449, t421, t349, t359],
    [t397, t313, t317, t401],
    [t359, t467, t419, t313],
    [t337, t353, t397, t317],
    [t461, t431, t349, t421],
    [t383, t353, t337, t349],
    [t379, t359, t431, t353],
    [t457, t313, t331, t449],
    [t461, t373, t317, t347],
    [t389, t409, t433, t461],
    [t367, t379, t359, t461],
    [t359, t397, t419, t461],
    [t367, t487, t313, t379],
    [t433, t331, t373, t353],
    [t443, t467, t383, t359],
    [t461, t401, t313, t397]],
  [
    [t347, t467, t373],
    [t449, t463, t487, t419],
    [t353, t409, t463],
    [t311, t337, t379, t467],
    [t401, t397, t313, t359],
    [t401, t383, t419, t431],
    [t397, t313, t487],
    [t367, t311, t457, t359],
    [t433, t409, t359, t347],
    [t389, t379, t449, t463],
    [t479, t457, t317, t349],
    [t389, t349, t421, t379],
    [t419, t409, t337, t311],
    [t467, t479, t347, t367],
    [t383, t461, t331, t349],
    [t431, t401, t479],
    [t349, t397, t347, t389],
    [t389, t467, t419],
    [t433, t349, t457, t397],
    [t389, t349, t431, t439],
    [t337, t317, t367, t443],
    [t409, t337, t359, t317],
    [t463, t419, t367, t349],
    [t347, t317, t467],
    [t397, t479, t439, t373],
    [t457, t439, t463]]]

theorem checked1622 : wideTest 812123265686261514460290022829671411049301580734950714017371080073462810322643 7 20 30 53 matrix1622 = true := by decide +kernel

theorem core1622 : WideCore 7 20 30 :=
  wide_core (by decide) (by decide) (by decide) (by decide) height1622 checked1622


theorem signs1623 : SignData.shapeSignsWith 7 20 33 [3, 5, 7, 11, 13] = true := by decide +kernel

theorem pair1623 : SmallSat.pairCheck 7 20 33 0 = true := by decide +kernel

theorem height1623 : WideHeight 7 20 33 58 :=
  wideHeight (rounds := 0) (L := 2005) (j := 5) (by decide +kernel) signs1623 pair1623
    (by decide +kernel) (by unfold Quad.floorTest; decide +kernel) (by decide +kernel)

noncomputable def matrix1623 : List (List (List Table)) := [
  [
    [t373, t419, t317, t389],
    [t337, t467, t433, t331],
    [t433, t317, t457, t337],
    [t397, t349, t461, t409],
    [t311, t439, t317, t331],
    [t467, t389, t331, t311],
    [t409, t463, t419, t311],
    [t421, t431, t449, t317],
    [t401, t313, t379, t331],
    [t449, t379, t389, t409],
    [t359, t457, t331, t373],
    [t337, t463, t359, t383],
    [t397, t419, t353, t313],
    [t433, t449, t389, t379],
    [t379, t373, t467, t401],
    [t449, t479, t317, t373],
    [t439, t431, t337, t383],
    [t433, t401, t311, t431],
    [t433, t419, t359, t347],
    [t431, t421, t311, t433],
    [t389, t421, t331, t409],
    [t397, t401, t421, t479],
    [t467, t331, t419, t317],
    [t463, t311, t347, t449],
    [t409, t367, t337, t433],
    [t433, t439, t449, t317],
    [t379, t367, t337, t421],
    [t463, t313, t439, t317]],
  [
    [t359, t431, t383, t479],
    [t389, t467, t401, t457],
    [t337, t397, t439, t457],
    [t431, t331, t367, t383],
    [t383, t397, t349, t419],
    [t439, t433, t409, t367],
    [t461, t373, t433, t347],
    [t383, t349, t367, t313],
    [t389, t373, t337, t457],
    [t479, t373, t311, t401],
    [t449, t347, t331, t367],
    [t373, t317, t397, t439],
    [t389, t359, t487, t457],
    [t373, t439, t311, t347],
    [t419, t443, t379, t389],
    [t389, t347, t349, t337],
    [t353, t467, t317, t379],
    [t449, t337, t421, t313],
    [t373, t317, t313, t467],
    [t479, t409, t467],
    [t337, t409, t349, t367],
    [t367, t461, t449, t373],
    [t419, t311, t373, t443],
    [t461, t331, t401, t337],
    [t439, t347, t443, t421],
    [t367, t457, t383],
    [t401, t353, t421, t439],
    [t353, t359, t317, t311]],
  [
    [t461, t421, t431, t331],
    [t389, t349, t383, t457],
    [t439, t379, t311, t359],
    [t443, t419, t349, t313],
    [t311, t331, t463, t367],
    [t449, t347, t431],
    [t367, t311, t313, t419],
    [t347, t337, t379, t421],
    [t359, t331, t463, t449],
    [t401, t389, t359, t397],
    [t479, t337, t317],
    [t337, t421, t431],
    [t373, t431, t449, t311],
    [t359, t419, t347, t409],
    [t421, t349, t449],
    [t443, t353, t389, t313],
    [t367, t379, t347, t487],
    [t431, t433, t311],
    [t479, t421, t409, t349],
    [t449, t353, t359, t409],
    [t367, t457, t347],
    [t359, t401, t463, t397],
    [t443, t331, t461, t347],
    [t419, t353, t421],
    [t443, t449, t349, t311],
    [t359, t337, t353, t373],
    [t467, t337, t311, t349],
    [t311, t367, t353]]]

theorem checked1623 : wideTest 812123265686261514460290022829671411049301580734950714017371080073462810322643 7 20 33 58 matrix1623 = true := by decide +kernel

theorem core1623 : WideCore 7 20 33 :=
  wide_core (by decide) (by decide) (by decide) (by decide) height1623 checked1623


theorem signs1624 : SignData.shapeSignsWith 7 20 34 [3, 5, 7, 13, 17] = true := by decide +kernel

theorem pair1624 : SmallSat.pairCheck 7 20 34 0 = true := by decide +kernel

theorem height1624 : WideHeight 7 20 34 61 :=
  wideHeight (rounds := 0) (L := 1823) (j := 5) (by decide +kernel) signs1624 pair1624
    (by decide +kernel) (by unfold Quad.floorTest; decide +kernel) (by decide +kernel)

noncomputable def matrix1624 : List (List (List Table)) := [
  [
    [t337, t359, t421, t461],
    [t373, t389, t349, t367],
    [t389, t443, t353, t331],
    [t449, t443, t359, t409],
    [t419, t461, t457, t463],
    [t389, t347, t317, t431],
    [t457, t431, t433, t367],
    [t389, t383, t317, t421],
    [t419, t443, t439, t313],
    [t443, t373, t317, t353],
    [t367, t353, t331, t389],
    [t461, t379, t383, t389],
    [t431, t443, t347, t449],
    [t457, t383, t433, t337],
    [t419, t467, t373, t457],
    [t433, t317, t359, t349],
    [t331, t467, t409, t439],
    [t419, t461, t397, t421],
    [t359, t313, t431, t401],
    [t409, t449, t463, t317],
    [t467, t379, t409, t349],
    [t463, t379, t349, t313],
    [t433, t347, t311, t349],
    [t487, t401, t353, t409],
    [t397, t431, t331, t467],
    [t467, t487, t353, t347],
    [t337, t389, t443, t419],
    [t461, t487, t359, t317],
    [t409, t457, t419, t347],
    [t337, t409, t379, t349]],
  [
    [t457, t421, t367, t359],
    [t457, t439, t379, t373],
    [t359, t463, t313, t461],
    [t383, t367, t439, t421],
    [t431, t311, t313, t449],
    [t353, t397, t419, t347],
    [t419, t337, t443, t353],
    [t383, t317, t409],
    [t359, t373, t383, t331],
    [t331, t383, t317, t337],
    [t383, t487, t359, t349],
    [t431, t457, t331, t347],
    [t479, t463, t359, t317],
    [t373, t439, t367, t419],
    [t461, t347, t439, t409],
    [t431, t463, t443, t389],
    [t337, t313, t389, t349],
    [t433, t449, t331, t397],
    [t397, t487, t431, t359],
    [t443, t463, t449, t311],
    [t317, t463, t461, t337],
    [t479, t359, t467, t313],
    [t467, t313, t409, t401],
    [t439, t479, t311, t337],
    [t409, t419, t359, t463],
    [t401, t331, t467, t439],
    [t421, t373, t359, t353],
    [t439, t353, t347, t367],
    [t487, t449, t311, t479],
    [t449, t421, t487, t379]],
  [
    [t431, t487, t313],
    [t433, t449, t367, t331],
    [t479, t347, t349, t433],
    [t463, t439, t317, t379],
    [t479, t337, t379],
    [t479, t443, t373, t349],
    [t347, t421, t449, t359],
    [t461, t359, t439, t397],
    [t439, t443, t379, t349],
    [t397, t311, t317, t331],
    [t331, t347, t443, t397],
    [t421, t487, t401],
    [t359, t461, t467],
    [t457, t421, t439, t331],
    [t419, t457, t353, t349],
    [t383, t433, t317],
    [t311, t359, t349, t347],
    [t479, t353, t467, t347],
    [t431, t359, t347, t457],
    [t457, t487, t331],
    [t353, t449, t373],
    [t443, t373, t311, t457],
    [t353, t431, t337, t443],
    [t373, t463, t449],
    [t487, t479, t401, t463],
    [t401, t313, t443, t449],
    [t337, t461, t383, t389],
    [t443, t409, t367],
    [t443, t349, t383, t397],
    [t433, t337, t373, t311]]]

theorem checked1624 : wideTest 812123265686261514460290022829671411049301580734950714017371080073462810322643 7 20 34 61 matrix1624 = true := by decide +kernel

theorem core1624 : WideCore 7 20 34 :=
  wide_core (by decide) (by decide) (by decide) (by decide) height1624 checked1624


theorem signs1625 : SignData.shapeSignsWith 7 20 35 [3, 5, 7, 13] = true := by decide +kernel

theorem pair1625 : SmallSat.pairCheck 7 20 35 0 = true := by decide +kernel

theorem height1625 : WideHeight 7 20 35 67 :=
  wideHeight (rounds := 0) (L := 1541) (j := 5) (by decide +kernel) signs1625 pair1625
    (by decide +kernel) (by unfold Quad.floorTest; decide +kernel) (by decide +kernel)

noncomputable def matrix1625 : List (List (List Table)) := [
  [
    [t461, t331, t439, t337],
    [t479, t373, t331, t317],
    [t443, t457, t337, t317],
    [t397, t347, t409, t463],
    [t359, t337, t467, t421],
    [t421, t389, t311, t313],
    [t467, t461, t431, t419],
    [t449, t409, t479, t311],
    [t433, t331, t461, t487],
    [t449, t331, t419, t487],
    [t419, t443, t397, t331],
    [t397, t337, t379, t421],
    [t349, t353, t449, t317],
    [t443, t463, t439, t389],
    [t449, t331, t317, t311],
    [t419, t367, t467, t331],
    [t487, t383, t317, t359],
    [t409, t373, t431, t311],
    [t397, t379, t367, t373],
    [t397, t479, t347, t421],
    [t457, t433, t443, t439],
    [t397, t359, t331, t349],
    [t439, t347, t331, t443],
    [t397, t431, t337, t383],
    [t383, t419, t373, t349],
    [t461, t337, t449, t311],
    [t463, t479, t389, t317],
    [t449, t409, t331, t467],
    [t383, t397, t359, t449],
    [t379, t431, t317, t337],
    [t317, t331, t409, t449],
    [t397, t353, t449, t457],
    [t467, t347, t421, t373]],
  [
    [t367, t401, t433, t383],
    [t359, t389, t457, t443],
    [t313, t433, t367, t317],
    [t349, t353, t433, t311],
    [t349, t317, t467, t421],
    [t313, t353, t379, t311],
    [t379, t479, t347, t313],
    [t359, t479, t379, t367],
    [t479, t337, t367, t317],
    [t461, t431, t331, t419],
    [t397, t433, t313, t379],
    [t421, t353, t383, t389],
    [t487, t457, t367, t359],
    [t419, t461, t337, t347],
    [t463, t331, t311, t317],
    [t313, t421, t467, t311],
    [t479, t337, t449, t461],
    [t461, t359, t383, t311],
    [t443, t487, t409, t383],
    [t359, t421, t317, t379],
    [t379, t439, t313, t359],
    [t359, t331, t389, t401],
    [t313, t353, t419, t349],
    [t449, t419, t383, t349],
    [t457, t311, t359, t467],
    [t347, t313, t367, t439],
    [t439, t373, t463, t479],
    [t439, t383, t389, t349],
    [t449, t349, t467, t373],
    [t487, t349, t331, t449],
    [t389, t311, t313, t349],
    [t349, t457, t421, t317],
    [t397, t463, t313, t421]],
  [
    [t443, t349, t421, t347],
    [t373, t347, t401, t359],
    [t467, t401, t439, t409],
    [t449, t373, t401, t463],
    [t383, t439, t337, t349],
    [t373, t449, t389],
    [t479, t379, t313],
    [t409, t311, t383, t439],
    [t349, t409, t337, t359],
    [t379, t337, t439, t449],
    [t349, t337, t367, t311],
    [t461, t431, t367, t373],
    [t433, t457, t367, t353],
    [t389, t349, t313, t383],
    [t439, t313, t349, t337],
    [t359, t419, t337, t457],
    [t439, t367, t421, t347],
    [t367, t421, t331, t353],
    [t457, t331, t317, t433],
    [t433, t383, t337, t353],
    [t463, t359, t439, t433],
    [t449, t461, t359, t401],
    [t431, t353, t439, t389],
    [t449, t373, t419, t389],
    [t479, t443, t433],
    [t467, t379, t383, t463],
    [t373, t353, t433, t311],
    [t373, t443, t463],
    [t433, t367, t347, t353],
    [t353, t397, t401, t463],
    [t479, t347, t463],
    [t373, t379, t443],
    [t317, t383, t419]]]

theorem checked1625 : wideTest 812123265686261514460290022829671411049301580734950714017371080073462810322643 7 20 35 67 matrix1625 = true := by decide +kernel

theorem core1625 : WideCore 7 20 35 :=
  wide_core (by decide) (by decide) (by decide) (by decide) height1625 checked1625


theorem signs1626 : SignData.shapeSignsWith 7 20 38 [3, 5, 7, 13, 19, 31] = true := by decide +kernel

theorem pair1626 : SmallSat.pairCheck 7 20 38 0 = true := by decide +kernel

theorem height1626 : WideHeight 7 20 38 51 :=
  wideHeight (rounds := 0) (L := 2633) (j := 5) (by decide +kernel) signs1626 pair1626
    (by decide +kernel) (by unfold Quad.floorTest; decide +kernel) (by decide +kernel)

noncomputable def matrix1626 : List (List (List Table)) := [
  [
    [t467, t457, t331, t353],
    [t349, t433, t337, t311],
    [t433, t349, t457, t337],
    [t463, t401, t317, t347],
    [t337, t347, t457, t353],
    [t383, t467, t479, t349],
    [t463, t479, t389, t379],
    [t421, t389, t431, t373],
    [t463, t409, t461, t337],
    [t359, t461, t467, t431],
    [t313, t397, t383, t367],
    [t397, t349, t367, t431],
    [t431, t463, t467, t311],
    [t457, t317, t419, t479],
    [t461, t431, t487, t347],
    [t409, t419, t317, t349],
    [t389, t353, t431, t367],
    [t373, t383, t487, t467],
    [t331, t389, t311, t349],
    [t431, t349, t397, t317],
    [t359, t421, t383, t433],
    [t313, t443, t487, t383],
    [t487, t331, t389, t359],
    [t467, t443, t431, t337],
    [t397, t401, t379, t457]],
  [
    [t463, t397, t311, t347],
    [t449, t389, t487, t311],
    [t389, t397, t359, t313],
    [t461, t337, t389, t449],
    [t389, t383, t421, t349],
    [t419, t373, t433],
    [t317, t409, t313, t349],
    [t401, t487, t409, t389],
    [t373, t457, t421, t461],
    [t353, t311, t463, t421],
    [t479, t349, t401, t409],
    [t373, t443, t331, t487],
    [t353, t379, t373, t463],
    [t359, t397, t373, t449],
    [t433, t379, t313, t373],
    [t313, t421, t443, t383],
    [t383, t397, t433, t367],
    [t463, t461, t367, t337],
    [t419, t431, t449, t389],
    [t379, t463, t433, t353],
    [t317, t467, t331, t397],
    [t419, t353, t409, t479],
    [t457, t409, t383, t311],
    [t463, t347, t467, t487],
    [t367, t421, t313, t397]]]

theorem checked1626 : wideTest 812123265686261514460290022829671411049301580734950714017371080073462810322643 7 20 38 51 matrix1626 = true := by decide +kernel

theorem core1626 : WideCore 7 20 38 :=
  wide_core (by decide) (by decide) (by decide) (by decide) height1626 checked1626


end RudinSmall.Plus.Early
