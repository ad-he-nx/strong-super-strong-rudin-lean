module

/- Adapted from Evan Sinclair Smith, Pivot.SmallWideGroup299. The residue lists here cover inclusive window endpoints. -/

public import Rudin.Plus.Tables
public import Rudin.Plus.Sieve

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option maxRecDepth 32000
namespace RudinSmall.Plus.Early
open RudinEC RudinEC.SpanExtra RudinEC.SpanExtra.Shared

theorem signs1864 : SignData.shapeSignsWith 9 19 35 [3, 5, 7, 13, 19] = true := by decide +kernel

theorem pair1864 : SmallSat.pairCheck 9 19 35 0 = true := by decide +kernel

theorem height1864 : WideHeight 9 19 35 58 :=
  wideHeight (rounds := 0) (L := 1998) (j := 5) (by decide +kernel) signs1864 pair1864
    (by decide +kernel) (by unfold Quad.floorTest; decide +kernel) (by decide +kernel)

noncomputable def matrix1864 : List (List (List Table)) := [
  [
    [t401, t443, t373, t367],
    [t389, t317, t359, t419],
    [t479, t337, t397, t431],
    [t353, t397, t317, t311],
    [t433, t397, t449, t461],
    [t461, t449, t439, t317],
    [t347, t311, t457, t463],
    [t359, t349, t353, t313],
    [t467, t347, t379, t383],
    [t379, t401, t367, t313],
    [t401, t313, t463, t367],
    [t449, t409, t313, t347],
    [t461, t443, t373, t337],
    [t443, t373, t397, t457],
    [t443, t449, t349, t383],
    [t373, t421, t431, t353],
    [t467, t479, t379, t373],
    [t463, t311, t457, t313],
    [t379, t421, t337, t463],
    [t479, t311, t487, t373],
    [t463, t397, t311, t331],
    [t449, t379, t409, t439],
    [t461, t353, t401, t313],
    [t383, t401, t409, t467],
    [t401, t439, t359, t373],
    [t487, t439, t353, t379],
    [t463, t409, t461, t383],
    [t409, t367, t317, t421]],
  [
    [t449, t337, t397, t431],
    [t401, t379, t479, t461],
    [t353, t439, t331, t401],
    [t337, t359, t349, t379],
    [t421, t317, t337, t457],
    [t463, t367, t479, t389],
    [t463, t421, t379, t457],
    [t467, t347, t401, t443],
    [t409, t353, t463, t311],
    [t457, t311, t487, t373],
    [t311, t347, t479, t487],
    [t467, t409, t421, t349],
    [t421, t433, t439, t463],
    [t467, t313, t331, t337],
    [t401, t313, t379, t331],
    [t367, t421, t409, t373],
    [t467, t461, t433, t373],
    [t349, t313, t353, t367],
    [t383, t349, t331, t373],
    [t401, t443, t409, t317],
    [t461, t331, t337, t449],
    [t461, t409, t379, t383],
    [t337, t383, t313, t479],
    [t397, t439, t409, t433],
    [t433, t367, t389, t409],
    [t449, t379, t347],
    [t331, t457, t419, t397],
    [t461, t479, t373, t443]],
  [
    [t439, t479, t317, t443],
    [t349, t457, t479, t463],
    [t467, t457, t311],
    [t461, t359, t457, t317],
    [t349, t373, t479, t311],
    [t313, t337, t373],
    [t443, t367, t317, t349],
    [t337, t461, t479, t311],
    [t439, t457, t409],
    [t433, t331, t317, t421],
    [t457, t433, t347, t461],
    [t433, t337, t383, t379],
    [t443, t373, t313, t389],
    [t359, t383, t373, t367],
    [t443, t439, t347, t487],
    [t349, t401, t359],
    [t439, t337, t487, t397],
    [t367, t421, t487, t373],
    [t479, t349, t311, t353],
    [t439, t373, t397, t479],
    [t359, t331, t317, t313],
    [t379, t337, t331, t433],
    [t467, t313, t373, t317],
    [t349, t463, t367, t487],
    [t311, t409, t379, t449],
    [t353, t449, t431, t439],
    [t313, t331, t311],
    [t353, t367, t311]]]

theorem checked1864 : wideTest 812123265686261514460290022829671411049301580734950714017371080073462810322643 9 19 35 58 matrix1864 = true := by decide +kernel

theorem core1864 : WideCore 9 19 35 :=
  wide_core (by decide) (by decide) (by decide) (by decide) height1864 checked1864


theorem signs1865 : SignData.shapeSignsWith 9 20 32 [3, 5, 11, 23] = true := by decide +kernel

theorem pair1865 : SmallSat.pairCheck 9 20 32 0 = true := by decide +kernel

theorem height1865 : WideHeight 9 20 32 59 :=
  wideHeight (rounds := 0) (L := 1966) (j := 5) (by decide +kernel) signs1865 pair1865
    (by decide +kernel) (by unfold Quad.floorTest; decide +kernel) (by decide +kernel)

noncomputable def matrix1865 : List (List (List Table)) := [
  [
    [t379, t401, t317, t389],
    [t443, t419, t331, t479],
    [t439, t463, t383, t331],
    [t379, t457, t421, t359],
    [t337, t463, t373, t331],
    [t443, t457, t337, t463],
    [t379, t433, t479, t409],
    [t337, t397, t313, t349],
    [t479, t433, t401, t421],
    [t409, t317, t419, t449],
    [t443, t311, t419, t359],
    [t457, t431, t331, t419],
    [t379, t421, t401, t409],
    [t419, t367, t463, t401],
    [t443, t353, t463, t367],
    [t379, t401, t317, t347],
    [t479, t317, t331, t359],
    [t421, t401, t331, t373],
    [t379, t317, t419, t431],
    [t443, t487, t439, t433],
    [t367, t349, t353, t409],
    [t379, t337, t467, t389],
    [t467, t349, t487, t353],
    [t443, t311, t383, t439],
    [t379, t383, t433, t367],
    [t397, t331, t359, t487],
    [t449, t463, t389, t419],
    [t379, t419, t317, t463],
    [t443, t373, t457, t331]],
  [
    [t359, t317, t389, t349],
    [t439, t433, t397, t313],
    [t487, t397, t317, t337],
    [t367, t487, t479, t337],
    [t419, t443, t373, t439],
    [t421, t373, t317, t349],
    [t313, t409, t421, t349],
    [t383, t331, t317, t379],
    [t419, t457, t433, t421],
    [t457, t367, t487, t461],
    [t401, t383, t419, t449],
    [t397, t487, t383, t313],
    [t431, t379, t331, t439],
    [t461, t311, t383, t389],
    [t349, t317, t359, t467],
    [t431, t367, t487, t331],
    [t401, t463, t373, t337],
    [t449, t461, t331, t311],
    [t373, t431, t421, t359],
    [t359, t431, t443, t367],
    [t337, t457, t347, t433],
    [t457, t463, t349, t311],
    [t359, t347, t313, t433],
    [t397, t431, t409, t311],
    [t367, t431, t353, t331],
    [t467, t419, t313, t457],
    [t337, t479, t359, t347],
    [t373, t359, t431, t401],
    [t347, t479, t487, t353]],
  [
    [t311, t433, t347, t367],
    [t383, t367, t419, t431],
    [t431, t433, t457, t467],
    [t449, t443, t419, t349],
    [t461, t337, t389, t487],
    [t317, t337, t347],
    [t389, t337, t397, t467],
    [t337, t347, t311, t313],
    [t397, t433, t379],
    [t457, t347, t353, t487],
    [t311, t389, t353, t401],
    [t457, t461, t397, t313],
    [t449, t421, t397, t439],
    [t311, t439, t379, t337],
    [t431, t439, t353, t401],
    [t373, t313, t389, t487],
    [t431, t317, t449, t331],
    [t421, t311, t313, t389],
    [t461, t439, t331, t367],
    [t317, t379, t439, t383],
    [t401, t347, t431, t397],
    [t463, t421, t419],
    [t419, t479, t373, t397],
    [t479, t383, t439],
    [t401, t421, t349, t379],
    [t457, t431, t367, t467],
    [t311, t379, t331, t487],
    [t419, t461, t313],
    [t373, t421, t313, t347]]]

theorem checked1865 : wideTest 812123265686261514460290022829671411049301580734950714017371080073462810322643 9 20 32 59 matrix1865 = true := by decide +kernel

theorem core1865 : WideCore 9 20 32 :=
  wide_core (by decide) (by decide) (by decide) (by decide) height1865 checked1865


theorem signs1866 : SignData.shapeSignsWith 9 20 36 [3, 5, 11] = true := by decide +kernel

theorem pair1866 : SmallSat.pairCheck 9 20 36 0 = true := by decide +kernel

theorem height1866 : WideHeight 9 20 36 51 :=
  wideHeight (rounds := 0) (L := 2609) (j := 5) (by decide +kernel) signs1866 pair1866
    (by decide +kernel) (by unfold Quad.floorTest; decide +kernel) (by decide +kernel)

noncomputable def matrix1866 : List (List (List Table)) := [
  [
    [t331, t421, t311, t379],
    [t419, t421, t373, t331],
    [t373, t409, t313, t383],
    [t431, t419, t389, t449],
    [t461, t467, t349, t313],
    [t487, t331, t431, t421],
    [t433, t349, t331, t359],
    [t389, t349, t379, t313],
    [t353, t389, t379, t317],
    [t439, t367, t397, t317],
    [t467, t359, t311, t353],
    [t359, t457, t409, t331],
    [t461, t337, t373, t409],
    [t349, t487, t347, t389],
    [t439, t421, t389, t349],
    [t463, t337, t313, t347],
    [t463, t317, t461, t449],
    [t431, t461, t449, t349],
    [t359, t449, t409, t331],
    [t449, t409, t457, t383],
    [t359, t401, t397, t379],
    [t409, t397, t331, t347],
    [t467, t353, t439, t383],
    [t461, t347, t349, t479],
    [t433, t389, t401, t317]],
  [
    [t349, t367, t379, t311],
    [t433, t487, t461, t317],
    [t457, t449, t347, t467],
    [t467, t349, t463, t409],
    [t431, t389, t433, t353],
    [t379, t401, t373, t313],
    [t401, t331, t467, t373],
    [t419, t463, t331, t353],
    [t383, t401, t337, t431],
    [t463, t379, t421, t353],
    [t463, t433, t347, t479],
    [t389, t367, t431, t457],
    [t431, t487, t317, t397],
    [t467, t479, t317, t439],
    [t383, t311, t487, t337],
    [t313, t419, t383, t331],
    [t479, t461, t347, t349],
    [t433, t419, t463, t467],
    [t389, t449, t383, t439],
    [t433, t463, t331, t449],
    [t317, t401, t373, t409],
    [t389, t383, t433, t337],
    [t431, t367, t313, t467],
    [t349, t421, t379, t431],
    [t313, t331, t359, t379]],
  [
    [t353, t443, t311],
    [t383, t337, t457],
    [t353, t431, t383, t461],
    [t433, t367, t461, t389],
    [t389, t439, t421],
    [t421, t317, t337],
    [t367, t433, t401, t311],
    [t367, t431, t311],
    [t449, t439, t467, t373],
    [t379, t331, t389],
    [t401, t449, t313, t439],
    [t439, t313, t449, t347],
    [t331, t311, t439, t479],
    [t347, t467, t331, t479],
    [t353, t359, t349],
    [t431, t313, t401],
    [t409, t347, t401, t397],
    [t359, t401, t373],
    [t461, t311, t347, t313],
    [t349, t409, t421],
    [t379, t397, t449, t353],
    [t353, t383, t317],
    [t353, t349, t367, t373],
    [t479, t449, t349],
    [t401, t461, t389]]]

theorem checked1866 : wideTest 812123265686261514460290022829671411049301580734950714017371080073462810322643 9 20 36 51 matrix1866 = true := by decide +kernel

theorem core1866 : WideCore 9 20 36 :=
  wide_core (by decide) (by decide) (by decide) (by decide) height1866 checked1866


theorem signs1867 : SignData.shapeSignsWith 9 20 37 [3, 5, 7, 11, 17, 37] = true := by decide +kernel

theorem pair1867 : SmallSat.pairCheck 9 20 37 0 = true := by decide +kernel

theorem height1867 : WideHeight 9 20 37 65 :=
  wideHeight (rounds := 0) (L := 1606) (j := 5) (by decide +kernel) signs1867 pair1867
    (by decide +kernel) (by unfold Quad.floorTest; decide +kernel) (by decide +kernel)

noncomputable def matrix1867 : List (List (List Table)) := [
  [
    [t359, t461, t457, t379],
    [t439, t487, t401, t467],
    [t359, t373, t421, t311],
    [t431, t421, t389, t443],
    [t449, t347, t431, t311],
    [t359, t397, t313, t331],
    [t457, t397, t373, t311],
    [t359, t419, t383, t449],
    [t419, t487, t461, t317],
    [t367, t379, t443, t487],
    [t359, t337, t433, t379],
    [t433, t449, t419, t457],
    [t359, t449, t331, t389],
    [t433, t397, t389, t449],
    [t397, t467, t349, t461],
    [t359, t331, t479, t431],
    [t449, t349, t353, t433],
    [t359, t443, t479, t409],
    [t449, t331, t317, t389],
    [t397, t337, t401, t347],
    [t431, t397, t379, t331],
    [t461, t337, t433, t313],
    [t359, t449, t349, t389],
    [t379, t487, t353, t337],
    [t463, t409, t349, t421],
    [t443, t463, t313, t359],
    [t421, t439, t313, t397],
    [t443, t311, t409, t347],
    [t463, t439, t457, t317],
    [t431, t367, t317, t449],
    [t359, t439, t337, t409],
    [t449, t487, t337, t317]],
  [
    [t401, t311, t317, t359],
    [t373, t421, t401, t383],
    [t353, t433, t367, t379],
    [t419, t457, t467, t479],
    [t349, t331, t439, t337],
    [t401, t311, t337, t349],
    [t431, t421, t311, t313],
    [t421, t383, t409, t359],
    [t389, t443, t397],
    [t439, t461, t401, t431],
    [t479, t373, t331, t337],
    [t467, t449, t317, t383],
    [t317, t467, t359, t373],
    [t457, t349, t449, t331],
    [t431, t439, t349, t317],
    [t487, t467, t379, t439],
    [t443, t419, t367, t317],
    [t431, t479, t373, t457],
    [t433, t331, t367, t443],
    [t461, t419, t383, t421],
    [t401, t353, t419, t457],
    [t419, t383, t409],
    [t487, t419, t397, t367],
    [t439, t353, t431, t317],
    [t383, t461, t317, t421],
    [t373, t461, t367, t311],
    [t311, t431, t389, t379],
    [t397, t431, t401, t347],
    [t419, t347, t421, t439],
    [t487, t383, t457, t379],
    [t373, t353, t433, t439],
    [t461, t397, t349]]]

theorem checked1867 : wideTest 812123265686261514460290022829671411049301580734950714017371080073462810322643 9 20 37 65 matrix1867 = true := by decide +kernel

theorem core1867 : WideCore 9 20 37 :=
  wide_core (by decide) (by decide) (by decide) (by decide) height1867 checked1867


theorem signs1868 : SignData.shapeSignsWith 9 20 38 [3, 5, 11, 19, 29] = true := by decide +kernel

theorem pair1868 : SmallSat.pairCheck 9 20 38 0 = true := by decide +kernel

theorem height1868 : WideHeight 9 20 38 61 :=
  wideHeight (rounds := 0) (L := 1839) (j := 5) (by decide +kernel) signs1868 pair1868
    (by decide +kernel) (by unfold Quad.floorTest; decide +kernel) (by decide +kernel)

noncomputable def matrix1868 : List (List (List Table)) := [
  [
    [t367, t397, t379, t479],
    [t467, t337, t317, t367],
    [t431, t331, t379, t359],
    [t439, t383, t373, t337],
    [t443, t337, t421, t379],
    [t337, t431, t373, t367],
    [t467, t383, t463, t331],
    [t389, t359, t313, t383],
    [t353, t383, t331, t379],
    [t449, t317, t389, t461],
    [t463, t467, t433, t347],
    [t373, t317, t367, t461],
    [t419, t439, t317, t349],
    [t419, t463, t317, t347],
    [t457, t433, t373, t379],
    [t449, t433, t383, t337],
    [t311, t349, t383, t443],
    [t359, t449, t409, t353],
    [t449, t409, t353, t467],
    [t433, t463, t373, t311],
    [t463, t419, t431, t367],
    [t353, t379, t317, t359],
    [t449, t443, t463, t373],
    [t461, t349, t449, t467],
    [t359, t379, t409, t439],
    [t487, t461, t353, t367],
    [t467, t349, t389, t461],
    [t443, t347, t419, t331],
    [t463, t337, t443, t331],
    [t467, t379, t331, t337]],
  [
    [t359, t313, t317, t409],
    [t433, t409, t421, t359],
    [t401, t317, t479, t359],
    [t367, t311, t479, t317],
    [t457, t433, t421, t359],
    [t419, t389, t379, t349],
    [t409, t479, t463, t389],
    [t379, t383, t347, t421],
    [t331, t439, t353, t431],
    [t389, t409, t359, t383],
    [t449, t383, t443],
    [t487, t349, t401, t379],
    [t461, t331, t313, t349],
    [t373, t367, t311, t317],
    [t373, t419, t431, t313],
    [t433, t449, t421, t409],
    [t463, t379, t331, t431],
    [t353, t349, t331, t463],
    [t433, t443, t373, t383],
    [t401, t487, t311, t337],
    [t379, t409, t313, t421],
    [t449, t389, t439, t421],
    [t449, t457, t313, t379],
    [t373, t317, t337, t433],
    [t439, t367, t467, t397],
    [t389, t331, t347],
    [t331, t317, t347, t457],
    [t467, t439, t347, t389],
    [t439, t347, t367, t431],
    [t461, t487, t409, t421]]]

theorem checked1868 : wideTest 812123265686261514460290022829671411049301580734950714017371080073462810322643 9 20 38 61 matrix1868 = true := by decide +kernel

theorem core1868 : WideCore 9 20 38 :=
  wide_core (by decide) (by decide) (by decide) (by decide) height1868 checked1868


theorem signs1869 : SignData.shapeSignsWith 9 20 39 [3, 5, 11, 13, 19] = true := by decide +kernel

theorem pair1869 : SmallSat.pairCheck 9 20 39 0 = true := by decide +kernel

theorem height1869 : WideHeight 9 20 39 66 :=
  wideHeight (rounds := 0) (L := 1562) (j := 5) (by decide +kernel) signs1869 pair1869
    (by decide +kernel) (by unfold Quad.floorTest; decide +kernel) (by decide +kernel)

noncomputable def matrix1869 : List (List (List Table)) := [
  [
    [t397, t349, t359, t433],
    [t463, t349, t401, t461],
    [t337, t359, t313, t409],
    [t461, t383, t433, t349],
    [t461, t487, t331, t347],
    [t463, t367, t457, t311],
    [t359, t467, t337, t331],
    [t461, t359, t317, t379],
    [t431, t359, t487, t337],
    [t401, t383, t449, t467],
    [t449, t383, t353, t313],
    [t397, t463, t313, t337],
    [t431, t449, t317, t421],
    [t379, t409, t367, t431],
    [t449, t431, t353, t487],
    [t373, t313, t347, t409],
    [t479, t359, t421, t401],
    [t449, t379, t383, t349],
    [t433, t373, t463, t337],
    [t379, t443, t439, t397],
    [t461, t383, t367, t379],
    [t461, t317, t367, t421],
    [t439, t367, t397, t449],
    [t359, t373, t431, t353],
    [t449, t487, t409, t439],
    [t439, t463, t311, t467],
    [t443, t431, t467, t331],
    [t367, t379, t349, t443],
    [t439, t311, t331, t373],
    [t337, t457, t349, t379],
    [t461, t311, t337, t379],
    [t461, t313, t467, t401]],
  [
    [t313, t389, t353, t349],
    [t401, t347, t331, t311],
    [t421, t401, t443, t433],
    [t317, t439, t359, t467],
    [t409, t443, t433, t353],
    [t317, t313, t331, t421],
    [t457, t367, t317, t337],
    [t389, t311, t457, t443],
    [t401, t487, t337, t367],
    [t367, t397, t457, t419],
    [t401, t439, t337, t457],
    [t373, t353, t317, t347],
    [t331, t359, t313, t337],
    [t443, t367, t419, t347],
    [t367, t457, t347],
    [t409, t379, t353, t419],
    [t409, t443, t347, t313],
    [t449, t337, t409, t367],
    [t421, t311, t353, t379],
    [t373, t409, t461, t311],
    [t311, t347, t359, t353],
    [t383, t389, t433, t463],
    [t379, t347, t349, t463],
    [t467, t311, t449, t401],
    [t347, t433, t457, t311],
    [t449, t331, t443, t349],
    [t383, t367, t331],
    [t457, t313, t419, t311],
    [t443, t383, t487, t461],
    [t311, t367, t347, t317],
    [t443, t401, t487, t349],
    [t409, t317, t359, t313]]]

theorem checked1869 : wideTest 812123265686261514460290022829671411049301580734950714017371080073462810322643 9 20 39 66 matrix1869 = true := by decide +kernel

theorem core1869 : WideCore 9 20 39 :=
  wide_core (by decide) (by decide) (by decide) (by decide) height1869 checked1869


theorem signs1870 : SignData.shapeSignsWith 9 21 32 [3, 7, 11, 23] = true := by decide +kernel

theorem pair1870 : SmallSat.pairCheck 9 21 32 0 = true := by decide +kernel

theorem height1870 : WideHeight 9 21 32 68 :=
  wideHeight (rounds := 0) (L := 1479) (j := 5) (by decide +kernel) signs1870 pair1870
    (by decide +kernel) (by unfold Quad.floorTest; decide +kernel) (by decide +kernel)

noncomputable def matrix1870 : List (List (List Table)) := [
  [
    [t367, t467, t419, t349],
    [t311, t439, t479, t433],
    [t487, t359, t457, t379],
    [t487, t421, t389, t463],
    [t397, t419, t359, t421],
    [t443, t367, t337, t379],
    [t449, t419, t467, t331],
    [t373, t487, t383, t359],
    [t487, t409, t439, t337],
    [t431, t433, t317, t443],
    [t479, t409, t373, t461],
    [t337, t317, t373, t347],
    [t383, t467, t347, t421],
    [t487, t311, t331, t383],
    [t353, t311, t487, t409],
    [t443, t349, t439, t311],
    [t479, t401, t463, t347],
    [t443, t353, t379, t347],
    [t487, t443, t401, t331],
    [t409, t331, t479, t353],
    [t317, t347, t461, t421],
    [t401, t487, t439, t409],
    [t317, t331, t461, t443],
    [t311, t421, t433, t389],
    [t397, t419, t331, t439],
    [t449, t457, t397, t317],
    [t487, t449, t349, t313],
    [t479, t353, t463, t331],
    [t479, t487, t389, t421],
    [t443, t439, t359, t349],
    [t409, t457, t337, t367],
    [t421, t467, t479, t373],
    [t457, t431, t313, t487]],
  [
    [t439, t373, t379, t401],
    [t373, t421, t331, t311],
    [t431, t449, t349, t367],
    [t401, t359, t353, t313],
    [t337, t461, t317, t347],
    [t317, t347, t419, t409],
    [t439, t397, t419, t449],
    [t331, t433, t359, t337],
    [t347, t313, t421, t409],
    [t349, t317, t433, t353],
    [t461, t379, t389, t311],
    [t461, t409, t467, t353],
    [t389, t349, t313, t401],
    [t479, t383, t331, t353],
    [t463, t367, t409, t379],
    [t433, t479, t317, t397],
    [t349, t457, t383, t347],
    [t409, t431, t439, t401],
    [t389, t433, t421, t359],
    [t419, t487, t443],
    [t383, t467, t419, t353],
    [t463, t347, t457, t421],
    [t337, t389, t457, t349],
    [t367, t409, t311, t347],
    [t461, t439, t463, t457],
    [t449, t317, t419, t463],
    [t337, t311, t353, t379],
    [t419, t397, t311, t359],
    [t421, t389, t359, t311],
    [t421, t337, t409, t347],
    [t449, t317, t347, t409],
    [t419, t383, t337, t347],
    [t431, t409, t317, t401]],
  [
    [t353, t337, t401, t347],
    [t311, t443, t463, t331],
    [t349, t409, t337],
    [t467, t347, t479],
    [t311, t347, t449, t409],
    [t487, t337, t331, t313],
    [t457, t379, t337, t367],
    [t373, t383, t367, t401],
    [t419, t313, t457],
    [t467, t433, t397],
    [t389, t353, t359, t379],
    [t419, t317, t379, t431],
    [t397, t311, t487],
    [t311, t353, t449, t367],
    [t359, t317, t383],
    [t449, t439, t431, t373],
    [t349, t487, t311, t379],
    [t409, t457, t349, t359],
    [t367, t433, t421, t353],
    [t347, t461, t409, t311],
    [t317, t409, t439, t467],
    [t383, t373, t349, t457],
    [t449, t389, t331, t337],
    [t353, t383, t443],
    [t419, t373, t409, t443],
    [t461, t367, t311, t449],
    [t373, t479, t349, t419],
    [t397, t311, t419],
    [t349, t359, t383, t409],
    [t317, t443, t313],
    [t467, t347, t431, t439],
    [t379, t457, t367, t347],
    [t311, t379, t461, t479]]]

theorem checked1870 : wideTest 812123265686261514460290022829671411049301580734950714017371080073462810322643 9 21 32 68 matrix1870 = true := by decide +kernel

theorem core1870 : WideCore 9 21 32 :=
  wide_core (by decide) (by decide) (by decide) (by decide) height1870 checked1870


theorem signs1871 : SignData.shapeSignsWith 9 21 34 [3, 5, 7, 13, 17] = true := by decide +kernel

theorem pair1871 : SmallSat.pairCheck 9 21 34 0 = true := by decide +kernel

theorem height1871 : WideHeight 9 21 34 58 :=
  wideHeight (rounds := 0) (L := 2040) (j := 5) (by decide +kernel) signs1871 pair1871
    (by decide +kernel) (by unfold Quad.floorTest; decide +kernel) (by decide +kernel)

noncomputable def matrix1871 : List (List (List Table)) := [
  [
    [t359, t311, t337, t367],
    [t431, t337, t331, t367],
    [t373, t487, t353, t313],
    [t419, t461, t449, t353],
    [t439, t353, t311, t367],
    [t449, t311, t389, t337],
    [t463, t389, t409, t419],
    [t359, t367, t479, t373],
    [t379, t367, t433, t349],
    [t487, t331, t311, t383],
    [t337, t397, t347, t461],
    [t457, t433, t439, t331],
    [t373, t457, t359, t331],
    [t409, t439, t389, t359],
    [t337, t419, t443, t409],
    [t373, t463, t359, t419],
    [t443, t409, t347, t461],
    [t443, t313, t487, t373],
    [t479, t409, t467, t401],
    [t337, t431, t479, t331],
    [t467, t431, t331, t379],
    [t379, t457, t443, t421],
    [t373, t367, t449, t409],
    [t337, t383, t461, t313],
    [t409, t313, t397, t347],
    [t439, t373, t331, t401],
    [t353, t397, t479, t331],
    [t463, t419, t359, t313]],
  [
    [t449, t331, t379, t311],
    [t439, t449, t461, t367],
    [t349, t317, t443, t337],
    [t461, t379, t449, t439],
    [t383, t461, t419, t373],
    [t457, t421, t347, t353],
    [t449, t311, t421, t401],
    [t431, t311, t457, t359],
    [t421, t433, t331, t449],
    [t313, t419, t383, t359],
    [t373, t439, t317, t467],
    [t359, t349, t317, t379],
    [t379, t349, t443, t347],
    [t479, t419, t331, t313],
    [t359, t401, t311, t433],
    [t421, t487, t467, t313],
    [t367, t331, t379, t431],
    [t349, t467, t433, t487],
    [t359, t313, t457],
    [t439, t431, t467, t347],
    [t373, t409, t367, t317],
    [t449, t311, t353, t409],
    [t467, t349, t367, t313],
    [t461, t367, t409, t433],
    [t431, t379, t449, t487],
    [t479, t313, t349, t379],
    [t433, t449, t317, t461],
    [t433, t421, t431, t353]],
  [
    [t347, t443, t367],
    [t443, t353, t467, t311],
    [t409, t389, t467, t349],
    [t419, t349, t409, t367],
    [t401, t457, t317, t383],
    [t383, t337, t379],
    [t367, t313, t311, t421],
    [t487, t443, t421, t331],
    [t443, t317, t479, t419],
    [t379, t439, t337, t331],
    [t337, t397, t347, t311],
    [t401, t409, t349],
    [t383, t359, t449],
    [t457, t443, t311, t353],
    [t449, t431, t409],
    [t457, t479, t311],
    [t379, t463, t373, t409],
    [t349, t331, t463],
    [t449, t353, t433, t337],
    [t419, t317, t347, t313],
    [t397, t439, t479, t359],
    [t449, t479, t347, t331],
    [t463, t479, t467, t311],
    [t433, t479, t467],
    [t467, t331, t431, t349],
    [t353, t401, t449, t383],
    [t347, t331, t467, t431],
    [t367, t433, t383, t421]]]

theorem checked1871 : wideTest 812123265686261514460290022829671411049301580734950714017371080073462810322643 9 21 34 58 matrix1871 = true := by decide +kernel

theorem core1871 : WideCore 9 21 34 :=
  wide_core (by decide) (by decide) (by decide) (by decide) height1871 checked1871


end RudinSmall.Plus.Early
