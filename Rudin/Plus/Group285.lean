module

/- Adapted from Evan Sinclair Smith, Pivot.SmallWideGroup285. The residue lists here cover inclusive window endpoints. -/

public import Rudin.Plus.Tables
public import Rudin.Plus.Sieve

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option maxRecDepth 32000
namespace RudinSmall.Plus.Early
open RudinEC RudinEC.SpanExtra RudinEC.SpanExtra.Shared

theorem signs1753 : SignData.shapeSignsWith 8 19 36 [3, 7, 11, 17, 19] = true := by decide +kernel

theorem pair1753 : SmallSat.pairCheck 8 19 36 0 = true := by decide +kernel

theorem height1753 : WideHeight 8 19 36 51 :=
  wideHeight (rounds := 0) (L := 2604) (j := 5) (by decide +kernel) signs1753 pair1753
    (by decide +kernel) (by unfold Quad.floorTest; decide +kernel) (by decide +kernel)

noncomputable def matrix1753 : List (List (List Table)) := [
  [
    [t379, t419, t349, t401],
    [t479, t433, t443, t349],
    [t337, t397, t349, t311],
    [t449, t389, t401, t331],
    [t421, t433, t347, t409],
    [t373, t457, t467, t353],
    [t397, t467, t419, t479],
    [t467, t401, t443, t317],
    [t379, t373, t347, t349],
    [t419, t467, t347, t317],
    [t463, t439, t353, t431],
    [t337, t401, t431, t439],
    [t431, t449, t313, t331],
    [t419, t401, t373, t379],
    [t397, t487, t383, t367],
    [t439, t313, t353, t479],
    [t449, t317, t401, t313],
    [t443, t367, t431, t349],
    [t439, t397, t467, t379],
    [t397, t347, t449, t433],
    [t479, t401, t467, t313],
    [t433, t461, t449, t487],
    [t359, t337, t349, t479],
    [t449, t401, t409, t311],
    [t409, t397, t431, t353]],
  [
    [t311, t359, t383, t439],
    [t449, t353, t383, t347],
    [t311, t409, t463, t373],
    [t433, t409, t367, t317],
    [t367, t401, t337, t313],
    [t479, t467, t359, t373],
    [t359, t443, t467, t401],
    [t419, t421, t457, t353],
    [t311, t479, t349, t347],
    [t449, t433, t397, t311],
    [t431, t421, t337, t409],
    [t463, t397, t367, t433],
    [t457, t443, t331, t353],
    [t313, t359, t433, t373],
    [t463, t467, t431, t433],
    [t311, t337, t353, t421],
    [t487, t397, t439, t401],
    [t467, t311, t337, t367],
    [t359, t401, t431, t487],
    [t311, t379, t439, t487],
    [t431, t397, t331, t433],
    [t373, t317, t311, t397],
    [t419, t433, t379, t449],
    [t467, t457, t353, t401],
    [t349, t347, t353, t439]],
  [
    [t389, t337, t359],
    [t467, t397, t349],
    [t401, t389, t383],
    [t487, t317, t461],
    [t337, t443, t317, t331],
    [t389, t373, t443, t409],
    [t487, t409, t401],
    [t449, t347, t379],
    [t389, t463, t349],
    [t359, t383, t461, t347],
    [t457, t463, t383, t337],
    [t449, t383, t337],
    [t431, t313, t331],
    [t401, t347, t337],
    [t443, t383, t457],
    [t487, t419, t317],
    [t389, t401, t419, t479],
    [t379, t367, t337, t419],
    [t487, t421, t317],
    [t383, t449, t337, t373],
    [t353, t439, t367],
    [t389, t443, t487],
    [t439, t419, t313],
    [t367, t359, t463],
    [t443, t359, t479]]]

theorem checked1753 : wideTest 812123265686261514460290022829671411049301580734950714017371080073462810322643 8 19 36 51 matrix1753 = true := by decide +kernel

theorem core1753 : WideCore 8 19 36 :=
  wide_core (by decide) (by decide) (by decide) (by decide) height1753 checked1753


theorem signs1754 : SignData.shapeSignsWith 8 19 37 [3, 11, 19, 29, 37] = true := by decide +kernel

theorem pair1754 : SmallSat.pairCheck 8 19 37 0 = true := by decide +kernel

theorem height1754 : WideHeight 8 19 37 57 :=
  wideHeight (rounds := 0) (L := 2109) (j := 5) (by decide +kernel) signs1754 pair1754
    (by decide +kernel) (by unfold Quad.floorTest; decide +kernel) (by decide +kernel)

noncomputable def matrix1754 : List (List (List Table)) := [
  [
    [t311, t313, t389, t347],
    [t449, t457, t317, t353],
    [t467, t401, t433, t443],
    [t359, t379, t409, t367],
    [t461, t421, t439, t449],
    [t379, t467, t311, t461],
    [t449, t337, t317, t383],
    [t439, t397, t373, t359],
    [t389, t379, t439, t349],
    [t439, t373, t317, t331],
    [t479, t419, t409, t383],
    [t479, t389, t461, t487],
    [t419, t317, t401, t337],
    [t487, t463, t359, t349],
    [t383, t359, t409, t419],
    [t487, t397, t373, t409],
    [t379, t443, t373, t487],
    [t431, t311, t439, t463],
    [t449, t389, t457, t359],
    [t421, t331, t397, t317],
    [t487, t419, t331, t379],
    [t419, t439, t331, t433],
    [t421, t347, t379, t311],
    [t449, t389, t373, t421],
    [t467, t433, t373, t479],
    [t457, t349, t353, t443],
    [t461, t397, t463, t401],
    [t389, t313, t317, t467]],
  [
    [t467, t461, t419, t409],
    [t463, t397, t313, t373],
    [t379, t311, t397, t487],
    [t383, t397, t313, t443],
    [t347, t331, t349, t479],
    [t443, t433, t337],
    [t389, t487, t397, t317],
    [t479, t431, t347],
    [t439, t421, t397, t313],
    [t397, t457, t311, t353],
    [t449, t317, t311, t331],
    [t449, t331, t463, t479],
    [t457, t367, t349, t353],
    [t389, t397, t373, t457],
    [t479, t347, t359, t487],
    [t463, t383, t317, t311],
    [t383, t439, t337, t359],
    [t461, t449, t389, t337],
    [t443, t433, t421, t487],
    [t433, t439, t449, t337],
    [t397, t421, t443, t317],
    [t461, t433, t331, t367],
    [t311, t331, t421, t313],
    [t461, t317, t419, t443],
    [t409, t331, t311, t467],
    [t463, t317, t487, t401],
    [t449, t409, t439, t419],
    [t349, t439, t367, t373]]]

theorem checked1754 : wideTest 812123265686261514460290022829671411049301580734950714017371080073462810322643 8 19 37 57 matrix1754 = true := by decide +kernel

theorem core1754 : WideCore 8 19 37 :=
  wide_core (by decide) (by decide) (by decide) (by decide) height1754 checked1754


theorem signs1755 : SignData.shapeSignsWith 8 19 39 [3, 5, 11, 13, 19, 31] = true := by decide +kernel

theorem pair1755 : SmallSat.pairCheck 8 19 39 0 = true := by decide +kernel

theorem height1755 : WideHeight 8 19 39 65 :=
  wideHeight (rounds := 0) (L := 1648) (j := 5) (by decide +kernel) signs1755 pair1755
    (by decide +kernel) (by unfold Quad.floorTest; decide +kernel) (by decide +kernel)

noncomputable def matrix1755 : List (List (List Table)) := [
  [
    [t389, t439, t463, t367],
    [t461, t401, t311, t383],
    [t367, t421, t311, t461],
    [t463, t383, t313, t331],
    [t449, t439, t373, t349],
    [t449, t479, t359, t367],
    [t457, t349, t347, t311],
    [t467, t349, t409, t461],
    [t443, t359, t389, t463],
    [t353, t409, t389, t331],
    [t487, t313, t433, t311],
    [t331, t367, t439, t383],
    [t467, t353, t349, t457],
    [t421, t419, t349, t379],
    [t353, t383, t347, t311],
    [t311, t467, t389, t313],
    [t433, t479, t487, t353],
    [t409, t389, t401, t317],
    [t461, t367, t347, t313],
    [t487, t383, t397, t389],
    [t311, t433, t463, t439],
    [t461, t389, t311, t317],
    [t467, t349, t313, t353],
    [t443, t349, t409, t463],
    [t397, t317, t449, t431],
    [t439, t419, t317, t379],
    [t397, t487, t421, t373],
    [t443, t433, t461, t331],
    [t313, t431, t389, t419],
    [t463, t421, t401, t409],
    [t367, t389, t443, t383],
    [t347, t367, t317, t409]],
  [
    [t311, t487, t463, t373],
    [t379, t353, t317, t431],
    [t487, t433, t347, t317],
    [t359, t349, t443, t347],
    [t463, t431, t337, t397],
    [t311, t313, t331, t347],
    [t317, t379, t443, t353],
    [t479, t337, t433, t367],
    [t479, t337, t401],
    [t449, t457, t311, t431],
    [t359, t383, t311, t349],
    [t311, t433, t421, t317],
    [t313, t463, t409, t311],
    [t457, t337, t409, t313],
    [t421, t439, t479, t457],
    [t347, t397, t379, t421],
    [t311, t313, t463, t389],
    [t479, t409, t389, t349],
    [t457, t487, t467, t419],
    [t311, t347, t383, t439],
    [t461, t463, t419, t353],
    [t349, t449, t389, t317],
    [t449, t461, t467],
    [t359, t433, t397],
    [t311, t439, t433, t317],
    [t317, t397, t331, t373],
    [t367, t373, t347, t353],
    [t449, t383, t331, t347],
    [t487, t419, t383, t311],
    [t383, t461, t317, t337],
    [t311, t479, t443, t461],
    [t373, t317, t379, t313]]]

theorem checked1755 : wideTest 812123265686261514460290022829671411049301580734950714017371080073462810322643 8 19 39 65 matrix1755 = true := by decide +kernel

theorem core1755 : WideCore 8 19 39 :=
  wide_core (by decide) (by decide) (by decide) (by decide) height1755 checked1755


theorem signs1756 : SignData.shapeSignsWith 8 20 33 [3, 5, 11, 13] = true := by decide +kernel

theorem pair1756 : SmallSat.pairCheck 8 20 33 0 = true := by decide +kernel

theorem height1756 : WideHeight 8 20 33 72 :=
  wideHeight (rounds := 0) (L := 1333) (j := 5) (by decide +kernel) signs1756 pair1756
    (by decide +kernel) (by unfold Quad.floorTest; decide +kernel) (by decide +kernel)

noncomputable def matrix1756 : List (List (List Table)) := [
  [
    [t487, t419, t311, t373, t479],
    [t461, t409, t379, t353],
    [t353, t463, t401, t379],
    [t383, t349, t421, t311],
    [t449, t443, t461, t317],
    [t463, t359, t487, t479],
    [t431, t443, t359, t347],
    [t311, t401, t479, t379],
    [t337, t311, t401, t389],
    [t463, t317, t439, t401],
    [t479, t379, t487, t311],
    [t367, t419, t401, t439],
    [t397, t389, t347, t433],
    [t431, t373, t409, t313],
    [t367, t421, t359, t383],
    [t461, t401, t487, t367],
    [t337, t419, t401, t383],
    [t379, t367, t421, t389],
    [t431, t433, t337, t353],
    [t353, t449, t347, t311],
    [t397, t347, t313, t311],
    [t389, t467, t349, t431],
    [t431, t349, t467, t337],
    [t431, t349, t359, t373],
    [t461, t479, t311, t383],
    [t389, t331, t373, t367],
    [t433, t331, t457, t383],
    [t397, t367, t337, t443],
    [t487, t461, t389, t367],
    [t409, t317, t461, t367],
    [t433, t353, t311, t349],
    [t409, t311, t347, t439],
    [t359, t457, t331, t463],
    [t367, t457, t347, t379],
    [t349, t467, t313, t337]],
  [
    [t311, t409, t367, t331],
    [t479, t353, t379, t367],
    [t449, t467, t313, t443],
    [t479, t401, t347, t389],
    [t353, t457, t317, t337],
    [t431, t349, t479, t331],
    [t487, t317, t337, t349],
    [t367, t337, t463, t373],
    [t443, t331, t353, t419],
    [t379, t389, t359, t409],
    [t461, t443, t383, t353],
    [t383, t389, t373, t467],
    [t461, t421, t347, t419],
    [t373, t409, t461, t479],
    [t383, t317, t347, t439],
    [t383, t347, t331, t353],
    [t449, t401, t349, t439],
    [t479, t373, t331, t397],
    [t383, t379, t349, t331],
    [t367, t353, t359, t419],
    [t433, t463, t367, t349],
    [t401, t463, t397, t431],
    [t401, t421, t443, t331],
    [t443, t317, t367, t457],
    [t353, t479, t379, t313],
    [t479, t347, t353, t421],
    [t487, t401, t373, t389],
    [t439, t389, t311, t409],
    [t397, t401, t431, t443],
    [t443, t463, t439, t389],
    [t349, t389, t443, t311],
    [t389, t397, t311, t349],
    [t353, t367, t347, t449],
    [t347, t457, t409, t443],
    [t457, t353, t467, t431]],
  [
    [t397, t313, t317, t421, t389],
    [t367, t449, t457, t409],
    [t443, t409, t317, t347],
    [t397, t409, t317, t349],
    [t431, t463, t389],
    [t479, t443, t457, t367],
    [t349, t419, t313, t331],
    [t311, t379, t317, t421],
    [t337, t311, t419, t347],
    [t353, t383, t311],
    [t389, t443, t311, t373],
    [t419, t463, t313, t349],
    [t367, t487, t349],
    [t463, t373, t367, t479],
    [t373, t313, t353],
    [t487, t349, t439, t353],
    [t373, t383, t317],
    [t431, t487, t353, t347],
    [t401, t487, t449],
    [t461, t349, t331, t379],
    [t431, t397, t337, t373],
    [t457, t487, t461],
    [t463, t379, t467, t313],
    [t311, t419, t313, t439],
    [t463, t317, t367, t457],
    [t461, t463, t373],
    [t419, t467, t389, t311],
    [t457, t331, t409, t439],
    [t397, t449, t313],
    [t353, t397, t313, t331],
    [t409, t443, t311],
    [t463, t349, t347],
    [t367, t397, t383],
    [t431, t389, t421, t331],
    [t401, t487, t347, t431]]]

theorem checked1756 : wideTest 812123265686261514460290022829671411049301580734950714017371080073462810322643 8 20 33 72 matrix1756 = true := by decide +kernel

theorem core1756 : WideCore 8 20 33 :=
  wide_core (by decide) (by decide) (by decide) (by decide) height1756 checked1756


theorem signs1757 : SignData.shapeSignsWith 8 20 35 [3, 5, 7] = true := by decide +kernel

theorem pair1757 : SmallSat.pairCheck 8 20 35 0 = true := by decide +kernel

theorem height1757 : WideHeight 8 20 35 51 :=
  wideHeight (rounds := 0) (L := 2577) (j := 5) (by decide +kernel) signs1757 pair1757
    (by decide +kernel) (by unfold Quad.floorTest; decide +kernel) (by decide +kernel)

noncomputable def matrix1757 : List (List (List Table)) := [
  [
    [t373, t317, t383, t479],
    [t487, t331, t409, t353],
    [t487, t461, t317, t313],
    [t421, t461, t409, t337],
    [t443, t383, t311, t389],
    [t449, t383, t347, t433],
    [t457, t421, t337, t349],
    [t467, t439, t409, t317],
    [t487, t421, t449, t317],
    [t409, t337, t353, t349],
    [t487, t349, t337, t409],
    [t421, t367, t463, t331],
    [t337, t383, t463, t331],
    [t359, t347, t331, t317],
    [t373, t311, t401, t487],
    [t331, t457, t409, t433],
    [t443, t401, t467, t347],
    [t359, t367, t409, t317],
    [t397, t337, t457, t313],
    [t433, t457, t439, t317],
    [t431, t487, t349, t379],
    [t397, t443, t409, t421],
    [t311, t331, t379, t449],
    [t331, t373, t401, t449],
    [t479, t379, t311, t487]],
  [
    [t487, t367, t379, t479],
    [t449, t467, t359, t457],
    [t461, t431, t401, t389],
    [t353, t373, t383, t331],
    [t373, t311, t449, t457],
    [t409, t421, t479, t367],
    [t313, t359, t311, t433],
    [t421, t367, t409, t313],
    [t449, t313, t379, t467],
    [t379, t467, t311, t433],
    [t461, t331, t421, t433],
    [t487, t401, t353, t367],
    [t457, t431, t389, t433],
    [t383, t397, t479, t313],
    [t389, t379, t367, t397],
    [t449, t347, t479, t401],
    [t449, t397, t409, t311],
    [t389, t443, t349, t373],
    [t359, t367, t449, t353],
    [t379, t313, t463, t367],
    [t443, t467, t313, t317],
    [t373, t461, t431, t463],
    [t431, t479, t419, t397],
    [t463, t353, t457, t449],
    [t421, t347, t433, t409]],
  [
    [t311, t419, t331, t313],
    [t449, t337, t311, t443],
    [t379, t439, t367],
    [t487, t331, t317, t433],
    [t463, t337, t419, t383],
    [t467, t337, t379, t373],
    [t397, t383, t367],
    [t431, t487, t383, t439],
    [t359, t331, t373, t457],
    [t461, t313, t311, t443],
    [t431, t439, t463],
    [t457, t313, t359],
    [t401, t337, t457, t409],
    [t401, t347, t379, t461],
    [t389, t449, t317, t367],
    [t397, t431, t443, t311],
    [t331, t349, t353],
    [t389, t383, t401],
    [t311, t443, t353, t397],
    [t461, t353, t311, t397],
    [t467, t389, t349, t367],
    [t449, t317, t397],
    [t311, t373, t383, t397],
    [t461, t421, t349, t347],
    [t397, t449, t331, t431]]]

theorem checked1757 : wideTest 812123265686261514460290022829671411049301580734950714017371080073462810322643 8 20 35 51 matrix1757 = true := by decide +kernel

theorem core1757 : WideCore 8 20 35 :=
  wide_core (by decide) (by decide) (by decide) (by decide) height1757 checked1757


theorem signs1758 : SignData.shapeSignsWith 8 21 32 [3, 7, 11, 13] = true := by decide +kernel

theorem pair1758 : SmallSat.pairCheck 8 21 32 0 = true := by decide +kernel

theorem height1758 : WideHeight 8 21 32 57 :=
  wideHeight (rounds := 0) (L := 2081) (j := 5) (by decide +kernel) signs1758 pair1758
    (by decide +kernel) (by unfold Quad.floorTest; decide +kernel) (by decide +kernel)

noncomputable def matrix1758 : List (List (List Table)) := [
  [
    [t487, t457, t331, t349],
    [t433, t337, t353, t401],
    [t379, t463, t359, t461],
    [t421, t397, t313, t331],
    [t421, t347, t317, t373],
    [t421, t401, t383, t457],
    [t433, t479, t347, t467],
    [t373, t347, t431, t337],
    [t359, t313, t367, t373],
    [t389, t317, t431, t353],
    [t463, t347, t401, t359],
    [t337, t313, t443, t317],
    [t431, t467, t359, t337],
    [t401, t421, t331, t461],
    [t337, t389, t331, t317],
    [t349, t317, t331, t379],
    [t401, t367, t317, t331],
    [t389, t353, t373, t409],
    [t367, t349, t433, t439],
    [t449, t439, t409, t383],
    [t379, t313, t397, t347],
    [t419, t337, t383, t311],
    [t433, t379, t479, t367],
    [t467, t317, t409, t347],
    [t373, t457, t419, t487],
    [t397, t433, t463, t439],
    [t487, t479, t367, t353],
    [t349, t313, t409, t317]],
  [
    [t389, t347, t311, t367],
    [t313, t449, t359, t383],
    [t463, t487, t467, t359],
    [t443, t439, t389, t337],
    [t433, t401, t389, t397],
    [t487, t461, t439, t421],
    [t313, t439, t331, t479],
    [t359, t487, t433, t457],
    [t337, t409, t331, t317],
    [t401, t331, t419, t443],
    [t353, t313, t379, t347],
    [t367, t379, t467, t313],
    [t439, t409, t349, t457],
    [t337, t373, t419, t401],
    [t421, t317, t347, t367],
    [t347, t467, t367, t337],
    [t383, t353, t479, t439],
    [t397, t379, t373, t433],
    [t389, t487, t337, t443],
    [t353, t457, t379, t449],
    [t443, t409, t353, t317],
    [t433, t421, t461, t311],
    [t457, t443, t331, t409],
    [t461, t389, t431, t317],
    [t487, t337, t421, t467],
    [t463, t389, t331, t367],
    [t463, t389, t461, t457],
    [t449, t337, t373, t317]],
  [
    [t467, t457, t389, t379],
    [t409, t439, t457],
    [t359, t347, t421, t379],
    [t331, t479, t359, t419],
    [t331, t317, t457, t397],
    [t337, t353, t433, t373],
    [t347, t317, t421, t353],
    [t379, t317, t439, t373],
    [t313, t487, t449, t397],
    [t373, t349, t487, t443],
    [t443, t317, t347],
    [t463, t313, t373, t317],
    [t337, t409, t487, t421],
    [t457, t373, t337, t347],
    [t449, t439, t347],
    [t397, t311, t353],
    [t467, t463, t389, t353],
    [t367, t419, t487, t449],
    [t383, t379, t353, t313],
    [t467, t317, t461, t457],
    [t463, t431, t389, t379],
    [t461, t359, t311, t421],
    [t439, t317, t373],
    [t443, t379, t331, t313],
    [t449, t461, t317, t353],
    [t461, t401, t433, t331],
    [t317, t331, t401, t367],
    [t431, t383, t373, t359]]]

theorem checked1758 : wideTest 812123265686261514460290022829671411049301580734950714017371080073462810322643 8 21 32 57 matrix1758 = true := by decide +kernel

theorem core1758 : WideCore 8 21 32 :=
  wide_core (by decide) (by decide) (by decide) (by decide) height1758 checked1758


theorem signs1759 : SignData.shapeSignsWith 8 21 37 [3, 7, 13, 29, 37] = true := by decide +kernel

theorem pair1759 : SmallSat.pairCheck 8 21 37 0 = true := by decide +kernel

theorem height1759 : WideHeight 8 21 37 75 :=
  wideHeight (rounds := 0) (L := 1252) (j := 5) (by decide +kernel) signs1759 pair1759
    (by decide +kernel) (by unfold Quad.floorTest; decide +kernel) (by decide +kernel)

noncomputable def matrix1759 : List (List (List Table)) := [
  [
    [t367, t419, t421, t331],
    [t461, t409, t463, t337],
    [t401, t419, t457, t331],
    [t431, t463, t373, t353],
    [t457, t433, t331, t337],
    [t421, t409, t311, t397],
    [t461, t421, t317, t353],
    [t431, t367, t449, t389],
    [t359, t397, t431, t419],
    [t419, t317, t433, t449],
    [t359, t397, t313, t367],
    [t421, t331, t463, t347],
    [t433, t431, t367, t449],
    [t311, t449, t389, t313],
    [t367, t449, t373, t389],
    [t389, t439, t463, t347],
    [t373, t349, t463, t337],
    [t421, t353, t373, t311],
    [t463, t349, t409, t419],
    [t439, t457, t487, t349],
    [t433, t353, t487, t331],
    [t433, t383, t317, t449],
    [t359, t397, t379, t431],
    [t421, t367, t311, t467],
    [t467, t349, t421, t457],
    [t449, t317, t337, t479],
    [t449, t421, t467, t337],
    [t311, t331, t433, t347],
    [t353, t383, t467, t449],
    [t421, t409, t449, t397],
    [t439, t313, t449, t383],
    [t461, t359, t373, t317],
    [t431, t463, t317, t353],
    [t359, t353, t457, t421],
    [t431, t317, t349, t347],
    [t467, t373, t311, t409],
    [t467, t409, t353, t433]],
  [
    [t487, t383, t349, t443],
    [t383, t353, t389, t311],
    [t467, t337, t439, t313],
    [t373, t431, t367, t353],
    [t419, t311, t467, t383],
    [t431, t449, t317],
    [t487, t373, t347, t337],
    [t461, t443, t463, t331],
    [t311, t331, t347, t461],
    [t433, t311, t397, t457],
    [t379, t449, t439, t311],
    [t373, t439, t389, t313],
    [t421, t379, t449, t373],
    [t383, t373, t313, t359],
    [t419, t389, t467, t431],
    [t487, t331, t367, t401],
    [t463, t349, t367, t409],
    [t379, t467, t317, t419],
    [t461, t317, t313, t397],
    [t373, t317, t313, t397],
    [t313, t467, t347, t383],
    [t379, t331, t317, t419],
    [t421, t379, t373, t367],
    [t317, t461, t383, t313],
    [t379, t487, t383, t443],
    [t397, t431, t419, t457],
    [t389, t421, t353, t449],
    [t487, t317, t331, t467],
    [t373, t419, t409, t449],
    [t349, t389, t397, t421],
    [t383, t379, t401, t311],
    [t443, t367, t349, t401],
    [t349, t367, t331, t439],
    [t487, t347, t311, t353],
    [t359, t397, t331, t317],
    [t439, t353, t461, t367],
    [t373, t433, t349, t317]]]

theorem checked1759 : wideTest 812123265686261514460290022829671411049301580734950714017371080073462810322643 8 21 37 75 matrix1759 = true := by decide +kernel

theorem core1759 : WideCore 8 21 37 :=
  wide_core (by decide) (by decide) (by decide) (by decide) height1759 checked1759


theorem signs1760 : SignData.shapeSignsWith 8 22 33 [3, 5, 7, 11] = true := by decide +kernel

theorem pair1760 : SmallSat.pairCheck 8 22 33 0 = true := by decide +kernel

theorem height1760 : WideHeight 8 22 33 52 :=
  wideHeight (rounds := 0) (L := 2502) (j := 5) (by decide +kernel) signs1760 pair1760
    (by decide +kernel) (by unfold Quad.floorTest; decide +kernel) (by decide +kernel)

noncomputable def matrix1760 : List (List (List Table)) := [
  [
    [t347, t443, t349, t409],
    [t467, t383, t443, t317],
    [t487, t383, t353, t331],
    [t479, t347, t331, t337],
    [t443, t379, t359, t317],
    [t431, t461, t383, t443],
    [t449, t409, t311, t439],
    [t421, t397, t463, t311],
    [t431, t433, t467, t337],
    [t461, t449, t379, t443],
    [t457, t467, t463, t397],
    [t419, t359, t373, t431],
    [t379, t317, t349, t331],
    [t461, t401, t347, t349],
    [t353, t479, t347, t467],
    [t401, t379, t461, t311],
    [t479, t353, t463, t379],
    [t467, t487, t449, t359],
    [t449, t317, t367, t433],
    [t443, t311, t389, t401],
    [t487, t373, t443, t383],
    [t443, t479, t379, t401],
    [t397, t463, t317, t487],
    [t431, t463, t347, t467],
    [t463, t433, t359, t479]],
  [
    [t383, t449, t419, t439],
    [t379, t397, t337, t349],
    [t353, t409, t457, t373],
    [t359, t397, t347, t373],
    [t487, t383, t353, t367],
    [t311, t347, t349, t463],
    [t367, t487, t457, t337],
    [t439, t463, t353, t317],
    [t479, t433, t439, t463],
    [t311, t457, t383, t463],
    [t337, t431, t317, t479],
    [t409, t431, t439, t379],
    [t449, t359, t373, t409],
    [t311, t449, t331, t431],
    [t379, t487, t397, t317],
    [t431, t449, t419, t359],
    [t449, t373, t433, t443],
    [t389, t379, t461, t487],
    [t467, t383, t397, t431],
    [t337, t349, t353, t409],
    [t457, t449, t313, t347],
    [t389, t461, t349, t457],
    [t479, t449, t383, t431],
    [t439, t311, t401, t317],
    [t311, t331, t313, t349]],
  [
    [t443, t311, t409, t359],
    [t359, t401, t337, t409],
    [t461, t331, t419, t467],
    [t433, t349, t409, t389],
    [t359, t311, t379, t433],
    [t467, t419, t349, t373],
    [t419, t421, t353],
    [t401, t367, t419, t349],
    [t353, t373, t311],
    [t337, t317, t347],
    [t431, t337, t439, t397],
    [t383, t367, t331, t373],
    [t431, t421, t449, t331],
    [t383, t421, t337, t367],
    [t431, t463, t383, t331],
    [t439, t311, t373, t467],
    [t433, t353, t317, t449],
    [t389, t379, t349],
    [t353, t419, t461, t367],
    [t467, t313, t331],
    [t383, t331, t463, t349],
    [t461, t487, t463, t397],
    [t389, t409, t311, t367],
    [t479, t401, t337, t463],
    [t461, t337, t331]]]

theorem checked1760 : wideTest 812123265686261514460290022829671411049301580734950714017371080073462810322643 8 22 33 52 matrix1760 = true := by decide +kernel

theorem core1760 : WideCore 8 22 33 :=
  wide_core (by decide) (by decide) (by decide) (by decide) height1760 checked1760


end RudinSmall.Plus.Early
