module

/- Adapted from Evan Sinclair Smith, Pivot.SmallWideGroup327. The residue lists here cover inclusive window endpoints. -/

public import Rudin.Plus.Tables
public import Rudin.Plus.Sieve

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option maxRecDepth 32000
namespace RudinSmall.Plus.Early
open RudinEC RudinEC.SpanExtra RudinEC.SpanExtra.Shared

theorem signs2088 : SignData.shapeSignsWith 13 17 38 [3, 5, 7, 13, 17, 19] = true := by decide +kernel

theorem pair2088 : SmallSat.pairCheck 13 17 38 0 = true := by decide +kernel

theorem height2088 : WideHeight 13 17 38 56 :=
  wideHeight (rounds := 0) (L := 2170) (j := 5) (by decide +kernel) signs2088 pair2088
    (by decide +kernel) (by unfold Quad.floorTest; decide +kernel) (by decide +kernel)

noncomputable def matrix2088 : List (List (List Table)) := [
  [
    [t419, t461, t311, t383],
    [t331, t389, t317, t347],
    [t487, t353, t317, t389],
    [t433, t449, t317, t311],
    [t439, t467, t367, t313],
    [t367, t389, t409, t359],
    [t467, t439, t317, t367],
    [t439, t349, t383, t467],
    [t419, t443, t401, t383],
    [t457, t383, t337, t367],
    [t439, t383, t401, t337],
    [t433, t397, t389, t349],
    [t487, t317, t313, t409],
    [t439, t311, t353, t367],
    [t463, t383, t379, t443],
    [t461, t433, t337, t409],
    [t479, t401, t349, t311],
    [t337, t457, t317, t419],
    [t463, t409, t367, t313],
    [t379, t419, t479, t397],
    [t463, t313, t419, t397],
    [t409, t457, t433, t467],
    [t409, t317, t479, t349],
    [t439, t467, t457, t443],
    [t479, t317, t421, t389],
    [t367, t317, t467, t311],
    [t467, t353, t347, t367]],
  [
    [t373, t311, t337, t421],
    [t347, t313, t353, t379],
    [t317, t389, t331, t431],
    [t373, t353, t479, t421],
    [t349, t397, t487, t311],
    [t347, t317, t457, t389],
    [t431, t421, t337, t359],
    [t421, t331, t457, t419],
    [t401, t379, t463, t317],
    [t373, t439, t317, t353],
    [t313, t349, t379, t347],
    [t383, t419, t457, t461],
    [t373, t313, t337, t347],
    [t313, t349, t409, t479],
    [t349, t401, t317, t347],
    [t311, t349, t383, t409],
    [t419, t433, t389, t353],
    [t349, t421, t311, t313],
    [t373, t479, t337, t449],
    [t461, t379, t479, t331],
    [t419, t389, t311, t461],
    [t373, t347, t421],
    [t419, t389, t397, t379],
    [t317, t409, t431, t461],
    [t373, t331, t431],
    [t419, t379, t397, t317],
    [t313, t347, t383, t433]]]

theorem checked2088 : wideTest 812123265686261514460290022829671411049301580734950714017371080073462810322643 13 17 38 56 matrix2088 = true := by decide +kernel

theorem core2088 : WideCore 13 17 38 :=
  wide_core (by decide) (by decide) (by decide) (by decide) height2088 checked2088


theorem signs2089 : SignData.shapeSignsWith 13 17 39 [3, 11, 13, 17] = true := by decide +kernel

theorem pair2089 : SmallSat.pairCheck 13 17 39 0 = true := by decide +kernel

theorem height2089 : WideHeight 13 17 39 50 :=
  wideHeight (rounds := 0) (L := 2701) (j := 5) (by decide +kernel) signs2089 pair2089
    (by decide +kernel) (by unfold Quad.floorTest; decide +kernel) (by decide +kernel)

noncomputable def matrix2089 : List (List (List Table)) := [
  [
    [t349, t359, t347, t439],
    [t359, t409, t383, t337],
    [t347, t367, t401, t311],
    [t467, t379, t349, t311],
    [t479, t359, t349, t311],
    [t373, t349, t463, t443],
    [t401, t439, t367, t443],
    [t461, t467, t431, t397],
    [t337, t379, t373, t463],
    [t353, t349, t457, t337],
    [t479, t389, t397, t337],
    [t419, t317, t313, t439],
    [t401, t487, t479, t313],
    [t443, t457, t409, t337],
    [t467, t389, t313, t463],
    [t487, t421, t433, t311],
    [t443, t317, t439, t313],
    [t461, t337, t379, t383],
    [t419, t317, t337, t443],
    [t463, t367, t379, t317],
    [t479, t487, t337, t431],
    [t353, t449, t419, t383],
    [t347, t373, t433, t313],
    [t401, t313, t367, t419]],
  [
    [t311, t389, t479, t443],
    [t433, t443, t353],
    [t431, t443, t359],
    [t461, t401, t433],
    [t449, t313, t373, t367],
    [t353, t421, t331, t349],
    [t461, t347, t421, t349],
    [t433, t439, t331, t353],
    [t389, t373, t431, t419],
    [t433, t337, t449, t397],
    [t431, t353, t359, t401],
    [t479, t337, t359, t409],
    [t373, t397, t463, t337],
    [t401, t397, t317],
    [t433, t419, t463, t311],
    [t347, t373, t311, t421],
    [t397, t383, t433, t439],
    [t359, t349, t317],
    [t313, t409, t317, t461],
    [t433, t467, t359, t439],
    [t313, t467, t379, t409],
    [t401, t313, t379, t353],
    [t433, t439, t367, t487],
    [t373, t431, t443, t449]]]

theorem checked2089 : wideTest 812123265686261514460290022829671411049301580734950714017371080073462810322643 13 17 39 50 matrix2089 = true := by decide +kernel

theorem core2089 : WideCore 13 17 39 :=
  wide_core (by decide) (by decide) (by decide) (by decide) height2089 checked2089


theorem signs2090 : SignData.shapeSignsWith 13 18 32 [3, 5, 7, 13, 19] = true := by decide +kernel

theorem pair2090 : SmallSat.pairCheck 13 18 32 0 = true := by decide +kernel

theorem height2090 : WideHeight 13 18 32 51 :=
  wideHeight (rounds := 0) (L := 2550) (j := 5) (by decide +kernel) signs2090 pair2090
    (by decide +kernel) (by unfold Quad.floorTest; decide +kernel) (by decide +kernel)

noncomputable def matrix2090 : List (List (List Table)) := [
  [
    [t463, t397, t449, t349],
    [t463, t457, t359, t353],
    [t359, t443, t353, t379],
    [t479, t353, t467, t397],
    [t337, t373, t367, t439],
    [t347, t353, t467, t317],
    [t401, t433, t383, t443],
    [t449, t487, t359, t461],
    [t383, t349, t317, t367],
    [t313, t353, t349, t479],
    [t383, t347, t421, t367],
    [t433, t337, t389, t467],
    [t449, t331, t487, t337],
    [t383, t433, t457, t359],
    [t479, t367, t431, t337],
    [t449, t347, t479, t349],
    [t379, t461, t389, t449],
    [t487, t353, t421, t461],
    [t431, t457, t331, t359],
    [t401, t463, t397, t311],
    [t449, t439, t409, t457],
    [t479, t433, t431, t337],
    [t349, t383, t443, t389],
    [t457, t313, t331, t311],
    [t421, t431, t449, t313]],
  [
    [t449, t401, t419, t379],
    [t313, t389, t431, t401],
    [t457, t331, t439, t397],
    [t317, t433, t331, t311],
    [t479, t401, t331, t347],
    [t353, t349, t367, t359],
    [t431, t367, t461, t383],
    [t379, t433, t311, t439],
    [t419, t457, t431, t347],
    [t439, t349, t401, t457],
    [t337, t349, t373, t353],
    [t367, t349, t487, t359],
    [t463, t461, t313, t383],
    [t431, t349, t337, t353],
    [t463, t373, t353, t419],
    [t433, t317, t479, t409],
    [t353, t461, t347, t479],
    [t479, t359, t389],
    [t479, t461, t353, t373],
    [t461, t311, t467, t347],
    [t383, t433, t379, t419],
    [t359, t419, t347, t439],
    [t419, t379, t443, t353],
    [t433, t373, t353, t311],
    [t347, t379, t433, t463]],
  [
    [t443, t397, t331, t457],
    [t379, t431, t397, t449],
    [t479, t433, t367],
    [t311, t347, t317, t409],
    [t433, t461, t313, t397],
    [t311, t479, t337],
    [t383, t337, t347, t331],
    [t419, t317, t311, t431],
    [t479, t367, t401, t419],
    [t419, t317, t439, t373],
    [t373, t397, t317, t367],
    [t397, t421, t401],
    [t359, t337, t349, t487],
    [t401, t397, t353, t373],
    [t421, t457, t347, t313],
    [t313, t379, t397, t311],
    [t479, t449, t397, t379],
    [t353, t431, t347, t359],
    [t349, t379, t479, t353],
    [t479, t409, t419, t349],
    [t349, t373, t389, t311],
    [t419, t433, t353],
    [t439, t461, t359, t311],
    [t419, t433, t439, t409],
    [t449, t367, t397, t401]]]

theorem checked2090 : wideTest 812123265686261514460290022829671411049301580734950714017371080073462810322643 13 18 32 51 matrix2090 = true := by decide +kernel

theorem core2090 : WideCore 13 18 32 :=
  wide_core (by decide) (by decide) (by decide) (by decide) height2090 checked2090


theorem signs2091 : SignData.shapeSignsWith 13 18 36 [3, 5, 13, 23] = true := by decide +kernel

theorem pair2091 : SmallSat.pairCheck 13 18 36 0 = true := by decide +kernel

theorem height2091 : WideHeight 13 18 36 50 :=
  wideHeight (rounds := 0) (L := 2638) (j := 5) (by decide +kernel) signs2091 pair2091
    (by decide +kernel) (by unfold Quad.floorTest; decide +kernel) (by decide +kernel)

noncomputable def matrix2091 : List (List (List Table)) := [
  [
    [t479, t331, t379, t389],
    [t359, t349, t449, t439],
    [t347, t443, t379, t353],
    [t439, t487, t479, t397],
    [t379, t383, t449, t373],
    [t431, t311, t367, t443],
    [t353, t317, t479, t379],
    [t331, t347, t353, t401],
    [t359, t379, t443, t331],
    [t419, t439, t467, t347],
    [t419, t349, t487, t331],
    [t421, t383, t337, t479],
    [t373, t409, t359, t311],
    [t359, t331, t419, t457],
    [t397, t431, t373, t311],
    [t331, t313, t311, t431],
    [t389, t431, t439, t313],
    [t433, t317, t449, t359],
    [t461, t449, t401, t313],
    [t431, t311, t353, t439],
    [t359, t433, t439, t409],
    [t487, t461, t337, t439],
    [t457, t401, t337, t317],
    [t449, t379, t419, t433]],
  [
    [t353, t457, t397, t409],
    [t463, t313, t397, t331],
    [t463, t421, t317, t397],
    [t347, t311, t449, t331],
    [t433, t367, t347, t353],
    [t479, t421, t443, t347],
    [t461, t313, t449, t367],
    [t463, t373, t421, t401],
    [t463, t431, t467, t401],
    [t479, t317, t487],
    [t431, t353, t311, t347],
    [t373, t389, t331, t461],
    [t383, t347, t421, t331],
    [t463, t367, t443, t359],
    [t479, t337, t353, t359],
    [t419, t353, t317, t337],
    [t487, t397, t359, t337],
    [t379, t487, t419, t479],
    [t457, t331, t349, t373],
    [t389, t463, t367, t383],
    [t463, t331, t367, t317],
    [t349, t409, t457, t313],
    [t373, t389, t431, t347],
    [t347, t389, t331, t353]],
  [
    [t467, t457, t419],
    [t419, t349, t457, t347],
    [t409, t373, t461],
    [t419, t431, t311],
    [t479, t379, t317],
    [t397, t353, t433, t337],
    [t467, t487, t431],
    [t349, t401, t421],
    [t461, t331, t467, t397],
    [t467, t337, t317, t347],
    [t401, t347, t397],
    [t367, t433, t419],
    [t487, t383, t313, t421],
    [t479, t449, t419, t401],
    [t439, t373, t337],
    [t467, t347, t461, t443],
    [t311, t313, t389, t461],
    [t443, t313, t317, t311],
    [t397, t467, t311],
    [t353, t461, t389, t367],
    [t419, t359, t349],
    [t449, t367, t331, t337],
    [t349, t379, t367, t313],
    [t401, t443, t431, t353]]]

theorem checked2091 : wideTest 812123265686261514460290022829671411049301580734950714017371080073462810322643 13 18 36 50 matrix2091 = true := by decide +kernel

theorem core2091 : WideCore 13 18 36 :=
  wide_core (by decide) (by decide) (by decide) (by decide) height2091 checked2091


theorem signs2092 : SignData.shapeSignsWith 13 18 37 [3, 5, 13, 19, 37] = true := by decide +kernel

theorem pair2092 : SmallSat.pairCheck 13 18 37 0 = true := by decide +kernel

theorem height2092 : WideHeight 13 18 37 65 :=
  wideHeight (rounds := 0) (L := 1608) (j := 5) (by decide +kernel) signs2092 pair2092
    (by decide +kernel) (by unfold Quad.floorTest; decide +kernel) (by decide +kernel)

noncomputable def matrix2092 : List (List (List Table)) := [
  [
    [t419, t449, t311, t443],
    [t373, t347, t359, t311],
    [t433, t431, t353, t337],
    [t353, t439, t431, t337],
    [t463, t337, t373, t409],
    [t409, t461, t467, t449],
    [t467, t311, t419, t397],
    [t439, t379, t461, t313],
    [t347, t419, t457, t467],
    [t487, t337, t433, t383],
    [t431, t457, t317, t349],
    [t467, t337, t479, t373],
    [t419, t311, t367, t479],
    [t449, t431, t389, t379],
    [t389, t317, t349, t311],
    [t311, t479, t331, t463],
    [t397, t431, t457, t419],
    [t479, t373, t353, t331],
    [t439, t337, t449, t389],
    [t433, t467, t457, t353],
    [t479, t449, t443, t467],
    [t449, t373, t419, t431],
    [t439, t433, t331, t349],
    [t317, t419, t461, t331],
    [t331, t311, t353, t443],
    [t431, t367, t401, t487],
    [t389, t439, t331, t421],
    [t439, t389, t431, t349],
    [t337, t317, t443, t479],
    [t419, t383, t401, t331],
    [t421, t367, t349, t313],
    [t349, t433, t373, t457]],
  [
    [t383, t359, t431, t409],
    [t461, t449, t311, t337],
    [t421, t379, t317, t313],
    [t443, t349, t331, t353],
    [t359, t353, t389, t373],
    [t359, t397, t347, t401],
    [t461, t421, t433, t311],
    [t461, t467, t313, t409],
    [t479, t419, t449],
    [t479, t367, t373, t443],
    [t457, t431, t389, t373],
    [t389, t397, t317, t337],
    [t389, t443, t373, t421],
    [t461, t337, t347, t487],
    [t461, t311, t349, t379],
    [t443, t367, t421, t317],
    [t359, t401, t409, t367],
    [t359, t397, t401, t313],
    [t349, t373, t401, t367],
    [t461, t443, t373, t467],
    [t359, t463, t349, t419],
    [t359, t379, t479, t313],
    [t373, t349, t313, t311],
    [t409, t313, t311, t337],
    [t461, t449, t419, t331],
    [t359, t383, t397, t449],
    [t349, t389, t379, t439],
    [t433, t313, t421, t311],
    [t479, t431, t349, t389],
    [t479, t379, t347, t373],
    [t461, t409, t317, t421],
    [t379, t331, t397, t457]]]

theorem checked2092 : wideTest 812123265686261514460290022829671411049301580734950714017371080073462810322643 13 18 37 65 matrix2092 = true := by decide +kernel

theorem core2092 : WideCore 13 18 37 :=
  wide_core (by decide) (by decide) (by decide) (by decide) height2092 checked2092


theorem signs2093 : SignData.shapeSignsWith 13 18 38 [3, 5, 13, 19] = true := by decide +kernel

theorem pair2093 : SmallSat.pairCheck 13 18 38 0 = true := by decide +kernel

theorem height2093 : WideHeight 13 18 38 50 :=
  wideHeight (rounds := 0) (L := 2680) (j := 5) (by decide +kernel) signs2093 pair2093
    (by decide +kernel) (by unfold Quad.floorTest; decide +kernel) (by decide +kernel)

noncomputable def matrix2093 : List (List (List Table)) := [
  [
    [t449, t337, t359, t349],
    [t433, t457, t479, t359],
    [t359, t401, t379, t421],
    [t461, t401, t349, t331],
    [t401, t313, t449, t331],
    [t379, t409, t349, t313],
    [t347, t367, t433, t359],
    [t379, t367, t317, t337],
    [t373, t457, t353, t479],
    [t419, t379, t401, t467],
    [t397, t439, t353, t311],
    [t467, t353, t373, t331],
    [t359, t353, t349, t379],
    [t443, t313, t401, t349],
    [t373, t331, t449, t359],
    [t409, t457, t467, t419],
    [t337, t463, t401, t317],
    [t359, t383, t353, t419],
    [t449, t433, t337, t383],
    [t463, t421, t359, t389],
    [t337, t401, t439, t379],
    [t487, t353, t443, t337],
    [t331, t457, t313, t463],
    [t397, t431, t389, t349]],
  [
    [t461, t379, t359, t463],
    [t449, t349, t311, t313],
    [t353, t431, t419, t379],
    [t373, t463, t337, t317],
    [t431, t419, t443, t337],
    [t359, t457, t311, t373],
    [t353, t349, t373, t311],
    [t313, t353, t389, t409],
    [t379, t433, t331, t337],
    [t359, t401, t389, t433],
    [t419, t467, t461, t443],
    [t449, t383, t397, t331],
    [t449, t421, t409, t347],
    [t479, t353, t349, t331],
    [t419, t311, t389, t349],
    [t443, t337, t401, t373],
    [t397, t457, t347, t401],
    [t421, t389, t431, t337],
    [t443, t359, t389, t311],
    [t379, t439, t317, t367],
    [t401, t421, t313, t337],
    [t461, t373, t397, t311],
    [t359, t463, t449, t331],
    [t379, t439, t463, t317]]]

theorem checked2093 : wideTest 812123265686261514460290022829671411049301580734950714017371080073462810322643 13 18 38 50 matrix2093 = true := by decide +kernel

theorem core2093 : WideCore 13 18 38 :=
  wide_core (by decide) (by decide) (by decide) (by decide) height2093 checked2093


theorem signs2094 : SignData.shapeSignsWith 13 18 39 [3, 5, 7, 13] = true := by decide +kernel

theorem pair2094 : SmallSat.pairCheck 13 18 39 0 = true := by decide +kernel

theorem height2094 : WideHeight 13 18 39 59 :=
  wideHeight (rounds := 0) (L := 1931) (j := 5) (by decide +kernel) signs2094 pair2094
    (by decide +kernel) (by unfold Quad.floorTest; decide +kernel) (by decide +kernel)

noncomputable def matrix2094 : List (List (List Table)) := [
  [
    [t359, t317, t389, t457],
    [t439, t367, t379, t331],
    [t479, t401, t313, t431],
    [t383, t349, t457, t353],
    [t379, t419, t449, t439],
    [t449, t461, t359, t331],
    [t467, t383, t379, t337],
    [t487, t389, t479, t353],
    [t449, t379, t311, t359],
    [t457, t311, t373, t317],
    [t461, t337, t353, t349],
    [t433, t467, t367, t487],
    [t461, t401, t347, t431],
    [t359, t383, t421, t389],
    [t349, t421, t487, t367],
    [t419, t461, t331, t479],
    [t359, t421, t409, t367],
    [t373, t461, t487, t409],
    [t421, t449, t409, t313],
    [t461, t353, t347, t367],
    [t373, t367, t383, t463],
    [t439, t313, t311, t317],
    [t349, t433, t317, t439],
    [t379, t401, t353, t337],
    [t313, t373, t311, t401],
    [t433, t347, t421, t431],
    [t461, t431, t419, t487],
    [t397, t367, t331, t443],
    [t479, t353, t409, t487]],
  [
    [t479, t397, t389, t439],
    [t409, t367, t379, t373],
    [t359, t479, t461, t353],
    [t461, t359, t421, t311],
    [t359, t349, t353, t463],
    [t479, t367, t331, t431],
    [t379, t433, t419, t439],
    [t409, t311, t379, t347],
    [t349, t317, t331, t463],
    [t359, t421, t409, t433],
    [t433, t317, t313, t373],
    [t359, t311, t421, t389],
    [t463, t353, t389, t421],
    [t419, t349, t421, t347],
    [t317, t421, t389, t463],
    [t373, t479, t409, t313],
    [t349, t317, t359, t457],
    [t457, t379, t421, t353],
    [t359, t367, t353],
    [t421, t439, t449, t397],
    [t359, t467, t337, t383],
    [t379, t461, t367, t401],
    [t389, t443, t383, t409],
    [t457, t349, t479, t439],
    [t487, t353, t449, t347],
    [t359, t379, t421, t419],
    [t419, t487, t397],
    [t359, t349, t367, t419],
    [t401, t313, t311, t389]]]

theorem checked2094 : wideTest 812123265686261514460290022829671411049301580734950714017371080073462810322643 13 18 39 59 matrix2094 = true := by decide +kernel

theorem core2094 : WideCore 13 18 39 :=
  wide_core (by decide) (by decide) (by decide) (by decide) height2094 checked2094


theorem signs2095 : SignData.shapeSignsWith 13 19 33 [3, 5, 7, 11, 13, 19] = true := by decide +kernel

theorem pair2095 : SmallSat.pairCheck 13 19 33 0 = true := by decide +kernel

theorem height2095 : WideHeight 13 19 33 56 :=
  wideHeight (rounds := 0) (L := 2164) (j := 5) (by decide +kernel) signs2095 pair2095
    (by decide +kernel) (by unfold Quad.floorTest; decide +kernel) (by decide +kernel)

noncomputable def matrix2095 : List (List (List Table)) := [
  [
    [t373, t349, t401, t317],
    [t449, t353, t317, t421],
    [t443, t439, t311, t389],
    [t373, t419, t487, t389],
    [t419, t359, t401, t397],
    [t467, t389, t487, t313],
    [t443, t347, t383, t421],
    [t379, t349, t461, t431],
    [t409, t419, t421, t443],
    [t373, t337, t439, t409],
    [t449, t401, t317, t383],
    [t449, t421, t401, t349],
    [t373, t421, t379, t311],
    [t443, t367, t349, t313],
    [t379, t439, t433, t317],
    [t373, t433, t311, t349],
    [t467, t439, t359, t383],
    [t439, t443, t383, t389],
    [t373, t479, t331, t379],
    [t479, t359, t383, t433],
    [t457, t463, t401, t449],
    [t373, t389, t383, t313],
    [t317, t443, t353, t383],
    [t463, t439, t397, t383],
    [t443, t347, t421, t313],
    [t463, t389, t487, t431],
    [t311, t433, t349, t439]],
  [
    [t439, t337, t401, t409],
    [t383, t419, t461, t359],
    [t353, t349, t439, t443],
    [t431, t461, t449, t359],
    [t367, t331, t311, t439],
    [t449, t331, t467, t389],
    [t457, t433, t443, t347],
    [t383, t479, t337, t457],
    [t461, t389, t331, t349],
    [t401, t449, t383, t439],
    [t431, t367, t421, t311],
    [t359, t421, t401, t431],
    [t443, t461, t349, t401],
    [t383, t421, t389, t313],
    [t367, t419, t359, t331],
    [t487, t401, t349, t337],
    [t397, t487, t313, t449],
    [t349, t419, t443, t359],
    [t443, t419, t439, t379],
    [t389, t331, t359, t431],
    [t487, t431, t359, t379],
    [t359, t463, t431, t401],
    [t337, t311, t401, t479],
    [t421, t337, t443, t367],
    [t467, t317, t349, t397],
    [t383, t487, t359, t461],
    [t401, t419, t359, t389]],
  [
    [t467, t383, t433, t337],
    [t467, t409, t461],
    [t419, t401, t433, t353],
    [t353, t487, t433],
    [t317, t337, t461, t367],
    [t367, t331, t349, t449],
    [t337, t433, t353, t389],
    [t421, t353, t463, t397],
    [t461, t439, t449],
    [t383, t331, t337, t347],
    [t439, t467, t359, t353],
    [t463, t313, t337, t433],
    [t383, t461, t463, t487],
    [t367, t383, t431],
    [t479, t439, t419, t349],
    [t373, t487, t353, t317],
    [t349, t367, t419, t317],
    [t383, t409, t389, t349],
    [t401, t373, t463, t359],
    [t359, t463, t401, t349],
    [t379, t389, t311, t397],
    [t431, t487, t373, t349],
    [t431, t331, t353, t443],
    [t449, t349, t317, t463],
    [t439, t383, t479, t431],
    [t317, t449, t487],
    [t359, t457, t389]]]

theorem checked2095 : wideTest 812123265686261514460290022829671411049301580734950714017371080073462810322643 13 19 33 56 matrix2095 = true := by decide +kernel

theorem core2095 : WideCore 13 19 33 :=
  wide_core (by decide) (by decide) (by decide) (by decide) height2095 checked2095


end RudinSmall.Plus.Early
