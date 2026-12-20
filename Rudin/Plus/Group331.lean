module

/- Adapted from Evan Sinclair Smith, Pivot.SmallWideGroup331. The residue lists here cover inclusive window endpoints. -/

public import Rudin.Plus.Tables
public import Rudin.Plus.Sieve

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option maxRecDepth 32000
namespace RudinSmall.Plus.Early
open RudinEC RudinEC.SpanExtra RudinEC.SpanExtra.Shared

theorem signs2120 : SignData.shapeSignsWith 14 19 39 [3, 5, 7, 13, 19] = true := by decide +kernel

theorem pair2120 : SmallSat.pairCheck 14 19 39 0 = true := by decide +kernel

theorem height2120 : WideHeight 14 19 39 56 :=
  wideHeight (rounds := 0) (L := 2187) (j := 5) (by decide +kernel) signs2120 pair2120
    (by decide +kernel) (by unfold Quad.floorTest; decide +kernel) (by decide +kernel)

noncomputable def matrix2120 : List (List (List Table)) := [
  [
    [t337, t421, t347, t379],
    [t461, t367, t449, t313],
    [t461, t419, t431, t383],
    [t461, t487, t373, t359],
    [t337, t431, t317, t479],
    [t461, t353, t347, t379],
    [t353, t439, t457, t317],
    [t397, t461, t313, t337],
    [t463, t383, t419, t457],
    [t449, t373, t443, t479],
    [t439, t433, t331, t317],
    [t337, t439, t353, t311],
    [t467, t353, t383, t463],
    [t463, t443, t313, t409],
    [t443, t419, t421, t431],
    [t487, t367, t383, t311],
    [t433, t311, t397, t443],
    [t479, t379, t349, t443],
    [t373, t431, t331, t401],
    [t461, t463, t349, t347],
    [t463, t421, t313, t367],
    [t461, t431, t419, t487],
    [t479, t461, t383, t409],
    [t461, t449, t347, t443],
    [t373, t337, t401, t349],
    [t397, t353, t487, t383],
    [t463, t449, t433, t443]],
  [
    [t383, t439, t443, t397],
    [t373, t409, t433, t479],
    [t383, t317, t443, t337],
    [t479, t383, t373, t457],
    [t313, t449, t397, t379],
    [t331, t313, t367, t349],
    [t389, t433, t409, t487],
    [t457, t353, t349, t347],
    [t367, t353, t379, t349],
    [t317, t311, t337, t397],
    [t443, t461, t439, t433],
    [t397, t461, t457, t443],
    [t389, t367, t409],
    [t433, t353, t373, t419],
    [t467, t331, t487, t337],
    [t389, t367, t353, t401],
    [t467, t401, t349, t379],
    [t401, t433, t467, t409],
    [t313, t389, t401],
    [t397, t311, t373, t313],
    [t331, t401, t317, t443],
    [t389, t317, t353, t467],
    [t467, t383, t421, t409],
    [t383, t373, t317, t397],
    [t379, t389, t401, t317],
    [t313, t457, t409, t331],
    [t421, t401, t347, t379]]]

theorem checked2120 : wideTest 812123265686261514460290022829671411049301580734950714017371080073462810322643 14 19 39 56 matrix2120 = true := by decide +kernel

theorem core2120 : WideCore 14 19 39 :=
  wide_core (by decide) (by decide) (by decide) (by decide) height2120 checked2120


theorem signs2121 : SignData.shapeSignsWith 14 20 37 [3, 5, 7, 17, 23, 37] = true := by decide +kernel

theorem pair2121 : SmallSat.pairCheck 14 20 37 0 = true := by decide +kernel

theorem height2121 : WideHeight 14 20 37 50 :=
  wideHeight (rounds := 0) (L := 2653) (j := 5) (by decide +kernel) signs2121 pair2121
    (by decide +kernel) (by unfold Quad.floorTest; decide +kernel) (by decide +kernel)

noncomputable def matrix2121 : List (List (List Table)) := [
  [
    [t401, t379, t389, t317],
    [t347, t421, t317, t443],
    [t463, t433, t331, t467],
    [t419, t337, t359, t349],
    [t383, t401, t347, t379],
    [t347, t383, t317, t467],
    [t443, t409, t461, t311],
    [t479, t313, t367, t353],
    [t449, t313, t331, t373],
    [t367, t389, t463, t311],
    [t457, t367, t313, t331],
    [t433, t353, t409, t397],
    [t439, t331, t379, t349],
    [t401, t313, t367, t389],
    [t479, t331, t457, t397],
    [t313, t449, t379, t367],
    [t331, t373, t487, t401],
    [t457, t463, t419, t487],
    [t409, t379, t457, t331],
    [t479, t337, t359, t347],
    [t409, t401, t349, t419],
    [t439, t433, t431, t409],
    [t479, t317, t463, t379],
    [t433, t313, t463, t337]],
  [
    [t359, t367, t313, t433],
    [t461, t389, t349, t397],
    [t389, t431, t409],
    [t409, t311, t397, t331],
    [t443, t487, t463, t401],
    [t449, t461, t401, t487],
    [t461, t383, t311, t479],
    [t389, t317, t337, t313],
    [t463, t313, t359, t337],
    [t463, t431, t349, t367],
    [t479, t331, t401, t457],
    [t461, t349, t389, t331],
    [t373, t317, t433, t337],
    [t439, t331, t421, t397],
    [t443, t463, t487, t317],
    [t389, t461, t431, t383],
    [t461, t349, t487, t433],
    [t487, t317, t337, t373],
    [t463, t373, t439, t331],
    [t419, t359, t373, t421],
    [t419, t367, t389, t337],
    [t479, t461, t467, t313],
    [t443, t419, t347, t461],
    [t401, t367, t353, t331]]]

theorem checked2121 : wideTest 812123265686261514460290022829671411049301580734950714017371080073462810322643 14 20 37 50 matrix2121 = true := by decide +kernel

theorem core2121 : WideCore 14 20 37 :=
  wide_core (by decide) (by decide) (by decide) (by decide) height2121 checked2121


theorem signs2122 : SignData.shapeSignsWith 14 20 39 [3, 5, 7, 13, 19] = true := by decide +kernel

theorem pair2122 : SmallSat.pairCheck 14 20 39 0 = true := by decide +kernel

theorem height2122 : WideHeight 14 20 39 68 :=
  wideHeight (rounds := 0) (L := 1499) (j := 5) (by decide +kernel) signs2122 pair2122
    (by decide +kernel) (by unfold Quad.floorTest; decide +kernel) (by decide +kernel)

noncomputable def matrix2122 : List (List (List Table)) := [
  [
    [t367, t487, t467, t313],
    [t443, t353, t367, t389],
    [t461, t479, t389, t337],
    [t373, t317, t331, t449],
    [t439, t337, t419, t397],
    [t373, t359, t449, t409],
    [t449, t367, t397, t433],
    [t449, t421, t359, t367],
    [t457, t311, t461, t409],
    [t397, t353, t367, t347],
    [t449, t317, t347, t401],
    [t353, t347, t421, t467],
    [t443, t449, t311, t317],
    [t337, t457, t467, t347],
    [t479, t433, t379, t457],
    [t449, t367, t409, t467],
    [t487, t313, t367, t359],
    [t373, t419, t443, t337],
    [t479, t389, t359, t487],
    [t487, t479, t379, t373],
    [t353, t461, t337, t389],
    [t457, t439, t379, t311],
    [t479, t337, t457, t487],
    [t461, t359, t401, t433],
    [t449, t461, t331, t443],
    [t409, t379, t367, t467],
    [t479, t317, t409, t331],
    [t433, t421, t401, t463],
    [t487, t457, t439, t331],
    [t419, t487, t311, t421],
    [t431, t317, t367, t461],
    [t337, t349, t347, t401],
    [t397, t449, t379, t347]],
  [
    [t443, t311, t373, t383],
    [t383, t397, t379, t331],
    [t359, t311, t383, t349],
    [t433, t313, t461, t449],
    [t373, t313, t419, t421],
    [t349, t467, t317, t463],
    [t419, t349, t347, t359],
    [t397, t359, t367, t337],
    [t383, t367, t397, t353],
    [t487, t379, t419, t409],
    [t379, t421, t317, t479],
    [t383, t457, t367, t487],
    [t367, t397, t337, t311],
    [t419, t397, t389],
    [t389, t457, t359, t383],
    [t311, t349, t487, t383],
    [t443, t409, t367, t359],
    [t383, t479, t331, t349],
    [t443, t479, t367, t421],
    [t443, t439, t313, t359],
    [t467, t443, t347, t353],
    [t419, t313, t347, t431],
    [t337, t463, t389, t457],
    [t331, t359, t337, t479],
    [t367, t421, t449, t347],
    [t457, t439, t443, t367],
    [t443, t419, t457, t313],
    [t443, t409, t317],
    [t313, t433, t359, t337],
    [t443, t317, t367, t311],
    [t467, t337, t421, t317],
    [t397, t431, t487, t409],
    [t449, t457, t353, t463]]]

theorem checked2122 : wideTest 812123265686261514460290022829671411049301580734950714017371080073462810322643 14 20 39 68 matrix2122 = true := by decide +kernel

theorem core2122 : WideCore 14 20 39 :=
  wide_core (by decide) (by decide) (by decide) (by decide) height2122 checked2122


theorem signs2123 : SignData.shapeSignsWith 14 21 36 [3, 5, 7, 11] = true := by decide +kernel

theorem pair2123 : SmallSat.pairCheck 14 21 36 0 = true := by decide +kernel

theorem height2123 : WideHeight 14 21 36 51 :=
  wideHeight (rounds := 0) (L := 2632) (j := 5) (by decide +kernel) signs2123 pair2123
    (by decide +kernel) (by unfold Quad.floorTest; decide +kernel) (by decide +kernel)

noncomputable def matrix2123 : List (List (List Table)) := [
  [
    [t443, t487, t367, t347],
    [t379, t359, t463, t421],
    [t467, t397, t461, t367],
    [t401, t349, t409, t317],
    [t337, t373, t389, t397],
    [t487, t439, t359, t317],
    [t439, t467, t383, t311],
    [t467, t313, t397, t367],
    [t463, t449, t461, t409],
    [t449, t409, t467, t313],
    [t367, t487, t353, t461],
    [t439, t313, t443, t431],
    [t463, t487, t353, t467],
    [t383, t487, t367, t461],
    [t419, t421, t347, t349],
    [t439, t421, t337, t331],
    [t449, t433, t461, t457],
    [t467, t379, t419, t439],
    [t487, t401, t317, t457],
    [t379, t337, t401, t467],
    [t397, t311, t331, t349],
    [t463, t353, t373, t359],
    [t353, t389, t467, t401],
    [t487, t439, t331, t347],
    [t349, t389, t467, t311]],
  [
    [t457, t379, t421, t397],
    [t443, t487, t349, t373],
    [t443, t401, t409, t313],
    [t467, t461, t311, t359],
    [t409, t443, t311, t313],
    [t383, t317, t419, t331],
    [t421, t367, t317, t467],
    [t479, t397, t367, t421],
    [t443, t433, t317, t313],
    [t479, t349, t419, t331],
    [t457, t379, t431, t487],
    [t331, t421, t449, t317],
    [t347, t421, t359, t397],
    [t389, t349, t337, t347],
    [t349, t479, t347, t367],
    [t349, t467, t331, t479],
    [t419, t349, t467, t367],
    [t389, t313, t409],
    [t383, t313, t331, t433],
    [t337, t467, t367, t349],
    [t479, t359, t439, t487],
    [t373, t439, t487, t313],
    [t331, t337, t397, t379],
    [t311, t397, t461, t383],
    [t311, t389, t373, t383]],
  [
    [t449, t367, t433],
    [t449, t373, t457],
    [t461, t379, t367],
    [t487, t349, t431],
    [t373, t409, t337, t349],
    [t359, t439, t337, t349],
    [t311, t397, t463, t347],
    [t389, t487, t367, t353],
    [t353, t347, t421],
    [t467, t347, t317],
    [t461, t367, t337, t389],
    [t313, t419, t397, t379],
    [t383, t409, t353, t431],
    [t337, t443, t461],
    [t479, t347, t313, t367],
    [t409, t337, t419, t439],
    [t457, t349, t337, t347],
    [t389, t313, t449],
    [t467, t457, t419],
    [t461, t317, t467, t389],
    [t383, t449, t347, t409],
    [t353, t359, t443],
    [t367, t409, t433],
    [t359, t353, t449],
    [t337, t443, t433, t311]]]

theorem checked2123 : wideTest 812123265686261514460290022829671411049301580734950714017371080073462810322643 14 21 36 51 matrix2123 = true := by decide +kernel

theorem core2123 : WideCore 14 21 36 :=
  wide_core (by decide) (by decide) (by decide) (by decide) height2123 checked2123


theorem signs2124 : SignData.shapeSignsWith 14 21 37 [3, 7, 23, 37] = true := by decide +kernel

theorem pair2124 : SmallSat.pairCheck 14 21 37 0 = true := by decide +kernel

theorem height2124 : WideHeight 14 21 37 56 :=
  wideHeight (rounds := 0) (L := 2140) (j := 5) (by decide +kernel) signs2124 pair2124
    (by decide +kernel) (by unfold Quad.floorTest; decide +kernel) (by decide +kernel)

noncomputable def matrix2124 : List (List (List Table)) := [
  [
    [t421, t487, t367, t389],
    [t463, t449, t401, t479],
    [t433, t349, t313, t457],
    [t443, t467, t349, t359],
    [t313, t311, t449, t487],
    [t461, t373, t311, t313],
    [t419, t349, t317, t313],
    [t463, t331, t311, t349],
    [t463, t353, t383, t467],
    [t373, t467, t337, t457],
    [t419, t373, t353, t461],
    [t449, t313, t379, t383],
    [t443, t367, t433, t349],
    [t449, t313, t401, t467],
    [t487, t479, t433, t409],
    [t359, t313, t449, t431],
    [t401, t373, t347, t461],
    [t487, t317, t439, t379],
    [t461, t457, t317, t337],
    [t401, t389, t409, t419],
    [t419, t347, t443, t317],
    [t311, t389, t367, t461],
    [t313, t401, t449, t409],
    [t457, t311, t401, t347],
    [t373, t401, t311, t317],
    [t463, t347, t389, t359],
    [t419, t311, t439, t317]],
  [
    [t457, t383, t359, t401],
    [t359, t349, t311, t347],
    [t359, t419, t331, t373],
    [t487, t359, t349, t463],
    [t461, t383, t397, t311],
    [t419, t449, t461, t347],
    [t379, t383, t421, t467],
    [t383, t389, t349, t373],
    [t419, t379, t397, t317],
    [t421, t479, t317, t313],
    [t431, t397, t449, t487],
    [t457, t479, t383, t449],
    [t409, t419, t331, t317],
    [t467, t331, t353, t409],
    [t443, t313, t467, t311],
    [t353, t467, t379, t397],
    [t433, t419, t359, t463],
    [t419, t467, t383, t353],
    [t401, t373, t421, t331],
    [t431, t463, t389, t433],
    [t383, t449, t359, t331],
    [t331, t439, t353, t311],
    [t379, t439, t311, t317],
    [t487, t347, t383, t359],
    [t379, t349, t409, t331],
    [t467, t349, t311, t353],
    [t373, t383, t311, t463]]]

theorem checked2124 : wideTest 812123265686261514460290022829671411049301580734950714017371080073462810322643 14 21 37 56 matrix2124 = true := by decide +kernel

theorem core2124 : WideCore 14 21 37 :=
  wide_core (by decide) (by decide) (by decide) (by decide) height2124 checked2124


theorem signs2125 : SignData.shapeSignsWith 14 21 38 [3, 7, 17, 19] = true := by decide +kernel

theorem pair2125 : SmallSat.pairCheck 14 21 38 0 = true := by decide +kernel

theorem height2125 : WideHeight 14 21 38 55 :=
  wideHeight (rounds := 0) (L := 2264) (j := 5) (by decide +kernel) signs2125 pair2125
    (by decide +kernel) (by unfold Quad.floorTest; decide +kernel) (by decide +kernel)

noncomputable def matrix2125 : List (List (List Table)) := [
  [
    [t433, t359, t367, t461],
    [t419, t449, t337, t313],
    [t467, t353, t461, t439],
    [t463, t313, t311, t397],
    [t439, t467, t317, t347],
    [t461, t359, t313, t347],
    [t461, t463, t367, t383],
    [t449, t431, t419, t317],
    [t373, t457, t317, t409],
    [t449, t421, t439, t401],
    [t487, t353, t443, t359],
    [t461, t487, t421, t311],
    [t449, t439, t479, t461],
    [t401, t373, t421, t347],
    [t359, t463, t487, t373],
    [t367, t311, t383, t347],
    [t379, t331, t443, t317],
    [t421, t457, t359, t337],
    [t331, t311, t431, t359],
    [t439, t359, t379, t487],
    [t487, t439, t421, t379],
    [t461, t487, t347, t337],
    [t373, t457, t313, t487],
    [t331, t397, t359, t337],
    [t431, t313, t397, t379],
    [t487, t367, t311, t349],
    [t487, t467, t367, t313]],
  [
    [t401, t349, t409, t313],
    [t487, t347, t421, t313],
    [t487, t353, t409, t367],
    [t401, t487, t439],
    [t347, t313, t331, t337],
    [t409, t353, t373, t317],
    [t311, t433, t331, t379],
    [t409, t313, t461, t367],
    [t421, t349, t373, t431],
    [t373, t311, t479, t349],
    [t467, t457, t353, t347],
    [t383, t419, t467, t331],
    [t331, t311, t313, t383],
    [t311, t397, t313, t401],
    [t439, t337, t409, t373],
    [t373, t457, t353, t337],
    [t383, t467, t431, t409],
    [t487, t431, t461],
    [t463, t317, t409, t379],
    [t367, t311, t457, t409],
    [t359, t353, t349, t397],
    [t373, t311, t479, t337],
    [t421, t331, t313, t347],
    [t487, t317, t433, t467],
    [t367, t461, t431, t331],
    [t431, t359, t401],
    [t431, t397, t379, t317]]]

theorem checked2125 : wideTest 812123265686261514460290022829671411049301580734950714017371080073462810322643 14 21 38 55 matrix2125 = true := by decide +kernel

theorem core2125 : WideCore 14 21 38 :=
  wide_core (by decide) (by decide) (by decide) (by decide) height2125 checked2125


theorem signs2126 : SignData.shapeSignsWith 14 22 39 [3, 5, 7, 11, 13, 17] = true := by decide +kernel

theorem pair2126 : SmallSat.pairCheck 14 22 39 0 = true := by decide +kernel

theorem height2126 : WideHeight 14 22 39 50 :=
  wideHeight (rounds := 0) (L := 2686) (j := 5) (by decide +kernel) signs2126 pair2126
    (by decide +kernel) (by unfold Quad.floorTest; decide +kernel) (by decide +kernel)

noncomputable def matrix2126 : List (List (List Table)) := [
  [
    [t431, t331, t461, t349],
    [t443, t449, t347, t421],
    [t353, t479, t383, t443],
    [t337, t457, t313, t439],
    [t449, t401, t311, t337],
    [t479, t373, t443, t383],
    [t401, t367, t409, t389],
    [t467, t433, t311, t317],
    [t461, t449, t401, t457],
    [t443, t317, t353, t461],
    [t467, t457, t349, t443],
    [t457, t383, t367, t431],
    [t409, t457, t373, t461],
    [t379, t349, t373, t397],
    [t449, t379, t389, t431],
    [t379, t383, t419, t421],
    [t419, t367, t353, t467],
    [t373, t353, t383, t317],
    [t461, t479, t337, t389],
    [t331, t359, t397, t313],
    [t347, t421, t313, t431],
    [t373, t461, t401, t409],
    [t331, t389, t367, t487],
    [t401, t353, t433, t461]],
  [
    [t443, t409, t353, t421],
    [t383, t443, t317, t337],
    [t401, t317, t311, t421],
    [t443, t373, t311, t353],
    [t397, t311, t331, t419],
    [t419, t389, t313, t347],
    [t367, t331, t397, t349],
    [t457, t373, t479, t367],
    [t389, t313, t367, t379],
    [t439, t443, t337, t317],
    [t479, t439, t379, t317],
    [t443, t449, t431, t479],
    [t449, t367, t313, t431],
    [t457, t347, t433, t317],
    [t479, t401, t487, t353],
    [t467, t449, t383],
    [t383, t337, t359, t347],
    [t401, t349, t389, t439],
    [t311, t467, t389, t359],
    [t359, t347, t457, t467],
    [t311, t409, t401, t347],
    [t383, t467, t317, t337],
    [t479, t443, t331, t373],
    [t313, t337, t397, t379]]]

theorem checked2126 : wideTest 812123265686261514460290022829671411049301580734950714017371080073462810322643 14 22 39 50 matrix2126 = true := by decide +kernel

theorem core2126 : WideCore 14 22 39 :=
  wide_core (by decide) (by decide) (by decide) (by decide) height2126 checked2126


theorem signs2127 : SignData.shapeSignsWith 14 23 38 [3, 5, 7, 19, 23] = true := by decide +kernel

theorem pair2127 : SmallSat.pairCheck 14 23 38 0 = true := by decide +kernel

theorem height2127 : WideHeight 14 23 38 50 :=
  wideHeight (rounds := 0) (L := 2665) (j := 5) (by decide +kernel) signs2127 pair2127
    (by decide +kernel) (by unfold Quad.floorTest; decide +kernel) (by decide +kernel)

noncomputable def matrix2127 : List (List (List Table)) := [
  [
    [t397, t389, t349, t359],
    [t359, t353, t317, t349],
    [t479, t311, t349, t313],
    [t479, t467, t409, t373],
    [t439, t373, t419, t367],
    [t433, t331, t311, t449],
    [t439, t449, t347, t349],
    [t359, t431, t313, t463],
    [t439, t467, t359, t421],
    [t409, t311, t313, t337],
    [t479, t367, t443, t409],
    [t479, t433, t331, t439],
    [t359, t439, t449, t409],
    [t431, t401, t461, t419],
    [t439, t443, t317, t337],
    [t433, t457, t397, t311],
    [t463, t367, t431, t317],
    [t487, t347, t349, t401],
    [t479, t467, t431, t317],
    [t479, t349, t313, t359],
    [t463, t311, t419, t487],
    [t431, t397, t337, t457],
    [t389, t431, t467, t433],
    [t359, t317, t311, t349]],
  [
    [t487, t467, t421, t401],
    [t373, t353, t349, t347],
    [t487, t373, t433, t379],
    [t443, t349, t479, t373],
    [t347, t449, t409, t433],
    [t487, t317, t347, t367],
    [t373, t443, t461, t467],
    [t331, t409, t359, t467],
    [t419, t463, t397, t439],
    [t419, t317, t373, t383],
    [t467, t487, t463, t353],
    [t433, t311, t449, t373],
    [t419, t349, t401, t353],
    [t379, t449, t433, t359],
    [t421, t313, t349, t433],
    [t487, t443, t401, t397],
    [t431, t383, t401, t439],
    [t439, t373, t347, t383],
    [t317, t337, t421, t311],
    [t431, t421, t373, t433],
    [t373, t461, t401, t421],
    [t373, t353, t331, t349],
    [t431, t487, t311, t467],
    [t463, t397, t409, t359]]]

theorem checked2127 : wideTest 812123265686261514460290022829671411049301580734950714017371080073462810322643 14 23 38 50 matrix2127 = true := by decide +kernel

theorem core2127 : WideCore 14 23 38 :=
  wide_core (by decide) (by decide) (by decide) (by decide) height2127 checked2127


end RudinSmall.Plus.Early
