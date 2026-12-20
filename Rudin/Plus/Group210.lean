module

/- Adapted from Evan Sinclair Smith, Pivot.SmallWideGroup210. The residue lists here cover inclusive window endpoints. -/

public import Rudin.Plus.Tables
public import Rudin.Plus.Sieve

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option maxRecDepth 32000
namespace RudinSmall.Plus.Early
open RudinEC RudinEC.SpanExtra RudinEC.SpanExtra.Shared

theorem signs1173 : SignData.shapeSignsWith 5 7 27 [3, 5, 7, 11] = true := by decide +kernel

theorem pair1173 : SmallSat.pairCheck 5 7 27 0 = true := by decide +kernel

theorem height1173 : WideHeight 5 7 27 61 :=
  wideHeight (rounds := 0) (L := 1837) (j := 5) (by decide +kernel) signs1173 pair1173
    (by decide +kernel) (by unfold Quad.floorTest; decide +kernel) (by decide +kernel)

noncomputable def matrix1173 : List (List (List Table)) := [
  [
    [t449, t373, t433, t443],
    [t443, t419, t409, t389],
    [t431, t331, t347, t389],
    [t397, t433, t457, t313],
    [t419, t439, t359, t449],
    [t467, t487, t349, t379],
    [t433, t317, t311, t347],
    [t479, t443, t359, t349],
    [t419, t359, t311, t331],
    [t479, t347, t389, t317],
    [t443, t467, t397, t317],
    [t443, t463, t433, t379],
    [t397, t311, t383, t461],
    [t433, t467, t409, t419],
    [t463, t317, t359, t311],
    [t449, t457, t467, t313],
    [t419, t479, t409, t313],
    [t439, t337, t347, t421],
    [t449, t311, t457, t401],
    [t461, t359, t449, t401],
    [t401, t359, t389, t419],
    [t397, t463, t439, t449],
    [t443, t439, t479, t383],
    [t461, t443, t419, t397],
    [t433, t383, t457, t389],
    [t487, t467, t379, t383],
    [t479, t347, t433, t331],
    [t433, t397, t443, t359],
    [t479, t401, t449, t383],
    [t449, t349, t431, t467]],
  [
    [t443, t379, t311, t353],
    [t487, t367, t317, t331],
    [t359, t383, t421, t347],
    [t439, t313, t331, t467],
    [t401, t359, t347, t421],
    [t461, t479, t467, t347],
    [t383, t337, t463, t443],
    [t409, t467, t373, t331],
    [t463, t389, t409, t431],
    [t467, t433, t439, t311],
    [t449, t349, t389, t379],
    [t347, t337, t359, t379],
    [t487, t401, t443, t331],
    [t457, t439, t389, t311],
    [t311, t439, t347, t461],
    [t409, t353, t449, t443],
    [t487, t373, t379, t367],
    [t389, t433, t349, t347],
    [t461, t397, t467, t313],
    [t457, t433, t443, t317],
    [t347, t353, t457, t337],
    [t409, t439, t317, t461],
    [t409, t389, t419, t347],
    [t373, t359, t383, t389],
    [t457, t359, t467, t463],
    [t463, t457, t379, t439],
    [t409, t389, t337, t313],
    [t461, t401, t337, t457],
    [t419, t349, t461, t347],
    [t389, t431, t419]],
  [
    [t431, t313, t373, t337],
    [t331, t457, t419, t359],
    [t311, t349, t353, t331],
    [t449, t433, t461, t457],
    [t431, t331, t421, t337],
    [t389, t487, t349, t331],
    [t401, t359, t311, t347],
    [t421, t443, t359, t331],
    [t433, t467, t311, t419],
    [t401, t431, t397, t367],
    [t449, t389, t421, t409],
    [t487, t409, t419, t457],
    [t397, t311, t389, t443],
    [t389, t463, t449],
    [t449, t311, t313, t409],
    [t349, t383, t317, t373],
    [t431, t349, t347, t389],
    [t449, t313, t431, t379],
    [t431, t373, t457, t337],
    [t401, t359, t347, t379],
    [t439, t317, t461, t373],
    [t401, t397, t439, t409],
    [t463, t383, t331, t419],
    [t347, t433, t317, t461],
    [t461, t479, t443, t359],
    [t359, t389, t421, t347],
    [t463, t383, t421, t349],
    [t439, t313, t349, t409],
    [t421, t439, t349, t431],
    [t389, t431, t349, t419]],
  [
    [t347, t479, t397],
    [t439, t389, t463, t347],
    [t373, t457, t433, t401],
    [t317, t421, t433],
    [t317, t337, t419, t347],
    [t487, t467, t379],
    [t433, t401, t313],
    [t311, t443, t313, t373],
    [t383, t439, t409, t379],
    [t389, t349, t311],
    [t449, t349, t389, t401],
    [t467, t457, t461, t401],
    [t463, t313, t467],
    [t331, t443, t479],
    [t347, t467, t313, t317],
    [t421, t401, t331, t379],
    [t389, t359, t401],
    [t379, t313, t373, t443],
    [t383, t331, t337, t311],
    [t443, t317, t349, t439],
    [t317, t419, t379, t463],
    [t401, t379, t457, t317],
    [t349, t457, t353],
    [t449, t389, t487],
    [t383, t467, t463],
    [t439, t479, t467],
    [t311, t331, t479, t347],
    [t373, t439, t457],
    [t479, t383, t373, t389],
    [t317, t449, t463]]]

theorem checked1173 : wideTest 812123265686261514460290022829671411049301580734950714017371080073462810322643 5 7 27 61 matrix1173 = true := by decide +kernel

theorem core1173 : WideCore 5 7 27 :=
  wide_core (by decide) (by decide) (by decide) (by decide) height1173 checked1173


theorem signs1174 : SignData.shapeSignsWith 5 7 31 [3, 5, 7, 13, 31] = true := by decide +kernel

theorem pair1174 : SmallSat.pairCheck 5 7 31 0 = true := by decide +kernel

theorem height1174 : WideHeight 5 7 31 52 :=
  wideHeight (rounds := 0) (L := 2531) (j := 5) (by decide +kernel) signs1174 pair1174
    (by decide +kernel) (by unfold Quad.floorTest; decide +kernel) (by decide +kernel)

noncomputable def matrix1174 : List (List (List Table)) := [
  [
    [t479, t409, t383, t373],
    [t409, t367, t337, t317],
    [t337, t367, t389, t397],
    [t409, t379, t359, t401],
    [t467, t353, t409, t367],
    [t487, t461, t419, t373],
    [t359, t479, t311, t373],
    [t311, t401, t409, t433],
    [t443, t463, t359, t313],
    [t379, t389, t449, t419],
    [t467, t313, t449, t389],
    [t439, t389, t487, t337],
    [t461, t467, t311, t419],
    [t349, t409, t313, t359],
    [t397, t311, t359, t401],
    [t439, t449, t409, t349],
    [t419, t331, t433, t443],
    [t467, t439, t401, t421],
    [t463, t409, t379, t317],
    [t419, t331, t461, t467],
    [t467, t353, t337, t421],
    [t467, t479, t457, t433],
    [t449, t419, t463, t337],
    [t431, t331, t443, t313],
    [t443, t487, t311, t383]],
  [
    [t359, t461, t433, t457],
    [t383, t443, t349, t401],
    [t461, t457, t463, t443],
    [t347, t353, t331, t337],
    [t439, t383, t311, t349],
    [t449, t421, t313, t439],
    [t383, t397, t409, t461],
    [t401, t457, t337, t313],
    [t401, t317, t439, t443],
    [t409, t397, t317, t401],
    [t487, t337, t373, t313],
    [t449, t349, t367, t331],
    [t443, t317, t349, t353],
    [t337, t331, t487, t349],
    [t337, t389, t409, t467],
    [t383, t421, t349],
    [t461, t379, t311, t409],
    [t347, t337, t487, t331],
    [t359, t389, t467, t479],
    [t431, t367, t337, t461],
    [t443, t311, t479, t359],
    [t487, t359, t367, t311],
    [t457, t421, t379, t409],
    [t463, t431, t467, t331],
    [t431, t479, t401, t383]],
  [
    [t431, t401, t331],
    [t449, t379, t431, t383],
    [t443, t313, t359, t367],
    [t367, t379, t317, t337],
    [t379, t467, t409, t373],
    [t449, t431, t359],
    [t373, t331, t457, t431],
    [t311, t431, t461, t487],
    [t401, t317, t457, t313],
    [t431, t337, t353],
    [t419, t353, t331],
    [t449, t379, t389, t439],
    [t331, t337, t479, t373],
    [t367, t487, t311],
    [t353, t449, t487, t311],
    [t457, t421, t487, t313],
    [t479, t401, t337, t449],
    [t461, t383, t347, t409],
    [t487, t419, t337, t317],
    [t349, t433, t383, t373],
    [t431, t313, t383, t331],
    [t457, t409, t443, t337],
    [t373, t433, t337, t347],
    [t379, t331, t349, t389],
    [t401, t373, t353, t383]]]

theorem checked1174 : wideTest 812123265686261514460290022829671411049301580734950714017371080073462810322643 5 7 31 52 matrix1174 = true := by decide +kernel

theorem core1174 : WideCore 5 7 31 :=
  wide_core (by decide) (by decide) (by decide) (by decide) height1174 checked1174


theorem signs1175 : SignData.shapeSignsWith 5 7 32 [3, 5, 7] = true := by decide +kernel

theorem pair1175 : SmallSat.pairCheck 5 7 32 0 = true := by decide +kernel

theorem height1175 : WideHeight 5 7 32 75 :=
  wideHeight (rounds := 0) (L := 1250) (j := 5) (by decide +kernel) signs1175 pair1175
    (by decide +kernel) (by unfold Quad.floorTest; decide +kernel) (by decide +kernel)

noncomputable def matrix1175 : List (List (List Table)) := [
  [
    [t449, t409, t443, t313],
    [t443, t311, t359, t463],
    [t463, t317, t419, t461],
    [t443, t463, t367, t337],
    [t431, t487, t401, t317],
    [t487, t373, t359, t467],
    [t461, t487, t421, t431],
    [t439, t353, t311, t383],
    [t431, t419, t421, t367],
    [t353, t313, t461, t311],
    [t467, t487, t359, t383],
    [t439, t359, t353, t479],
    [t467, t439, t311, t409],
    [t443, t389, t349, t409],
    [t439, t383, t311, t367],
    [t487, t457, t313, t317],
    [t461, t367, t431, t331],
    [t467, t317, t401, t461],
    [t487, t359, t311, t313],
    [t431, t383, t389, t449],
    [t401, t397, t313, t467],
    [t461, t347, t463, t401],
    [t487, t433, t443, t367],
    [t431, t419, t349, t439],
    [t449, t439, t311, t421],
    [t367, t373, t409, t421],
    [t421, t311, t331, t409],
    [t449, t359, t313, t443],
    [t449, t467, t397, t347],
    [t467, t443, t409, t331],
    [t463, t439, t461, t487],
    [t401, t479, t353, t359],
    [t439, t353, t331, t383],
    [t463, t479, t349, t397],
    [t431, t433, t353, t349],
    [t487, t373, t449, t397],
    [t461, t367, t419, t421]],
  [
    [t383, t439, t349, t331],
    [t389, t379, t331, t311],
    [t461, t337, t487, t449],
    [t463, t359, t367, t421],
    [t463, t461, t313, t337],
    [t359, t313, t311],
    [t383, t337, t389, t449],
    [t449, t317, t479, t467],
    [t389, t463, t467, t347],
    [t401, t379, t383, t421],
    [t397, t367, t463, t487],
    [t421, t487, t461, t311],
    [t431, t467, t461, t433],
    [t487, t331, t401, t419],
    [t409, t457, t419, t311],
    [t461, t397, t313, t317],
    [t337, t379, t331, t419],
    [t449, t337, t479, t389],
    [t449, t431, t409, t383],
    [t433, t467, t317, t337],
    [t457, t331, t431, t421],
    [t457, t347, t313, t389],
    [t461, t331, t443, t439],
    [t367, t373, t317, t383],
    [t397, t421, t389, t433],
    [t419, t389, t347, t397],
    [t439, t313, t383, t463],
    [t431, t421, t479, t487],
    [t443, t379, t347, t331],
    [t367, t461, t311, t313],
    [t431, t397, t383, t313],
    [t409, t487, t389, t433],
    [t487, t367, t379, t317],
    [t449, t487, t317, t379],
    [t449, t487, t313, t463],
    [t461, t421, t313, t467],
    [t401, t449, t409, t439]],
  [
    [t353, t379, t337, t397],
    [t389, t421, t379, t331],
    [t401, t419, t367, t349],
    [t401, t463, t353, t347],
    [t449, t421, t359],
    [t433, t383, t367, t461],
    [t373, t313, t439],
    [t419, t317, t367, t433],
    [t487, t353, t383, t331],
    [t313, t379, t449, t401],
    [t367, t379, t443, t349],
    [t389, t419, t313],
    [t443, t433, t463, t389],
    [t313, t421, t463, t349],
    [t331, t337, t409, t439],
    [t457, t461, t397, t389],
    [t443, t401, t467, t373],
    [t359, t389, t317],
    [t439, t449, t353, t359],
    [t467, t317, t353, t367],
    [t449, t463, t359],
    [t401, t349, t379],
    [t401, t397, t383, t353],
    [t397, t463, t359, t379],
    [t419, t379, t331],
    [t373, t337, t389, t431],
    [t467, t383, t433, t349],
    [t439, t419, t379, t487],
    [t397, t401, t313, t347],
    [t401, t383, t331, t347],
    [t401, t419, t421, t359],
    [t449, t349, t383, t337],
    [t467, t317, t461],
    [t367, t311, t457, t389],
    [t313, t457, t421, t401],
    [t443, t401, t379],
    [t349, t379, t397, t457]]]

theorem checked1175 : wideTest 812123265686261514460290022829671411049301580734950714017371080073462810322643 5 7 32 75 matrix1175 = true := by decide +kernel

theorem core1175 : WideCore 5 7 32 :=
  wide_core (by decide) (by decide) (by decide) (by decide) height1175 checked1175


theorem signs1176 : SignData.shapeSignsWith 5 7 33 [3, 5, 7, 11, 13] = true := by decide +kernel

theorem pair1176 : SmallSat.pairCheck 5 7 33 0 = true := by decide +kernel

theorem height1176 : WideHeight 5 7 33 61 :=
  wideHeight (rounds := 0) (L := 1855) (j := 5) (by decide +kernel) signs1176 pair1176
    (by decide +kernel) (by unfold Quad.floorTest; decide +kernel) (by decide +kernel)

noncomputable def matrix1176 : List (List (List Table)) := [
  [
    [t401, t479, t457, t373],
    [t383, t367, t443, t401],
    [t439, t331, t373, t401],
    [t431, t353, t379, t479],
    [t449, t401, t457, t479],
    [t401, t383, t313, t349],
    [t349, t311, t421, t397],
    [t461, t373, t467, t359],
    [t347, t439, t383, t317],
    [t439, t457, t337, t409],
    [t443, t431, t389, t311],
    [t443, t421, t367, t359],
    [t449, t461, t401, t313],
    [t419, t463, t479, t449],
    [t359, t389, t467, t433],
    [t463, t347, t439, t383],
    [t439, t419, t457, t443],
    [t449, t487, t467, t311],
    [t439, t433, t419, t313],
    [t431, t349, t433, t449],
    [t467, t409, t337, t331],
    [t349, t331, t439, t347],
    [t367, t479, t421, t311],
    [t401, t397, t313, t409],
    [t449, t359, t397, t317],
    [t397, t337, t331, t443],
    [t487, t463, t367, t421],
    [t467, t457, t463, t433],
    [t443, t419, t331, t337],
    [t457, t421, t379, t443]],
  [
    [t461, t463, t347, t479],
    [t433, t349, t359, t443],
    [t467, t433, t331, t349],
    [t311, t487, t461, t331],
    [t373, t397, t487, t347],
    [t463, t311, t389, t337],
    [t367, t457, t383, t349],
    [t467, t373, t449, t359],
    [t373, t419, t389, t397],
    [t487, t331, t337, t379],
    [t463, t311, t331, t409],
    [t449, t419, t443, t373],
    [t379, t463, t367, t461],
    [t439, t331, t313, t397],
    [t401, t373, t409, t443],
    [t431, t449, t317, t347],
    [t463, t347, t337, t449],
    [t479, t337, t379, t313],
    [t379, t487, t337, t313],
    [t419, t467, t461, t479],
    [t397, t467, t419, t359],
    [t467, t397, t313, t419],
    [t389, t463, t311, t421],
    [t311, t367, t331, t337],
    [t431, t439, t457, t373],
    [t389, t367, t331, t379],
    [t379, t347, t383, t467],
    [t397, t337, t311, t389],
    [t449, t419, t421, t337],
    [t379, t331, t463, t461]],
  [
    [t359, t419, t347, t487],
    [t487, t347, t379, t311],
    [t461, t311, t349, t313],
    [t409, t331, t359, t313],
    [t313, t401, t389, t311],
    [t317, t311, t313, t359],
    [t431, t347, t373, t367],
    [t431, t433, t383],
    [t449, t349, t383],
    [t401, t397, t311, t367],
    [t419, t449, t337, t347],
    [t479, t349, t397, t379],
    [t401, t487, t317, t347],
    [t373, t349, t443, t331],
    [t479, t439, t389, t461],
    [t421, t467, t373, t349],
    [t367, t313, t317, t461],
    [t331, t347, t359, t449],
    [t443, t367, t359, t409],
    [t379, t421, t367, t311],
    [t337, t439, t383, t373],
    [t419, t379, t373, t311],
    [t389, t461, t401, t331],
    [t379, t397, t373],
    [t433, t349, t353, t397],
    [t389, t401, t383, t359],
    [t463, t367, t461, t467],
    [t419, t487, t347, t379],
    [t397, t313, t431],
    [t347, t397, t317, t389]]]

theorem checked1176 : wideTest 812123265686261514460290022829671411049301580734950714017371080073462810322643 5 7 33 61 matrix1176 = true := by decide +kernel

theorem core1176 : WideCore 5 7 33 :=
  wide_core (by decide) (by decide) (by decide) (by decide) height1176 checked1176


theorem signs1177 : SignData.shapeSignsWith 5 7 36 [3, 5, 7, 29, 31] = true := by decide +kernel

theorem pair1177 : SmallSat.pairCheck 5 7 36 0 = true := by decide +kernel

theorem height1177 : WideHeight 5 7 36 56 :=
  wideHeight (rounds := 0) (L := 2131) (j := 5) (by decide +kernel) signs1177 pair1177
    (by decide +kernel) (by unfold Quad.floorTest; decide +kernel) (by decide +kernel)

noncomputable def matrix1177 : List (List (List Table)) := [
  [
    [t443, t461, t383, t487],
    [t449, t317, t313, t379],
    [t419, t401, t461, t397],
    [t367, t331, t457, t311],
    [t401, t419, t359, t397],
    [t359, t379, t389, t409],
    [t409, t457, t421, t467],
    [t457, t349, t311, t443],
    [t487, t331, t421, t337],
    [t443, t349, t383, t421],
    [t389, t359, t317, t379],
    [t487, t409, t383, t313],
    [t359, t457, t367, t389],
    [t419, t401, t421, t443],
    [t331, t317, t373, t419],
    [t461, t449, t373, t409],
    [t431, t397, t383, t317],
    [t467, t353, t389, t313],
    [t487, t389, t337, t349],
    [t401, t443, t311, t337],
    [t353, t389, t337, t367],
    [t449, t373, t317, t311],
    [t383, t311, t349, t353],
    [t421, t367, t397, t461],
    [t443, t467, t311, t353],
    [t349, t313, t433, t383],
    [t467, t457, t349, t367]],
  [
    [t457, t421, t317, t331],
    [t479, t433, t409, t337],
    [t383, t419, t467, t443],
    [t443, t479, t367, t349],
    [t479, t433, t461, t409],
    [t349, t433, t359, t383],
    [t457, t353, t431, t313],
    [t359, t337, t419, t421],
    [t389, t313, t467, t317],
    [t479, t433, t487, t367],
    [t467, t367, t311, t317],
    [t349, t359, t397, t331],
    [t479, t433, t401, t389],
    [t389, t419, t383, t479],
    [t383, t443, t353],
    [t487, t431, t353, t443],
    [t461, t397, t463, t421],
    [t479, t331, t433, t487],
    [t449, t409, t317, t337],
    [t449, t463, t337, t379],
    [t461, t467, t433, t397],
    [t421, t313, t317, t461],
    [t449, t389, t439, t313],
    [t457, t379, t317],
    [t331, t431, t487, t353],
    [t479, t421, t433],
    [t449, t487, t379]],
  [
    [t461, t379, t373],
    [t383, t457, t409, t479],
    [t353, t421, t373],
    [t421, t359, t367, t373],
    [t421, t389, t401, t313],
    [t337, t479, t359],
    [t389, t401, t431, t467],
    [t317, t409, t379, t449],
    [t401, t379, t313],
    [t367, t373, t479, t359],
    [t421, t401, t311, t389],
    [t397, t463, t373],
    [t379, t359, t467],
    [t467, t457, t311, t433],
    [t463, t317, t349],
    [t317, t367, t401],
    [t401, t317, t337],
    [t331, t401, t389, t317],
    [t397, t367, t313],
    [t449, t313, t443],
    [t421, t409, t317, t397],
    [t337, t313, t331, t383],
    [t383, t449, t311, t431],
    [t373, t397, t383, t313],
    [t373, t421, t467, t359],
    [t349, t313, t311, t419],
    [t421, t397, t409]]]

theorem checked1177 : wideTest 812123265686261514460290022829671411049301580734950714017371080073462810322643 5 7 36 56 matrix1177 = true := by decide +kernel

theorem core1177 : WideCore 5 7 36 :=
  wide_core (by decide) (by decide) (by decide) (by decide) height1177 checked1177


theorem signs1178 : SignData.shapeSignsWith 5 7 37 [3, 5, 7, 37] = true := by decide +kernel

theorem pair1178 : SmallSat.pairCheck 5 7 37 0 = true := by decide +kernel

theorem height1178 : WideHeight 5 7 37 57 :=
  wideHeight (rounds := 0) (L := 2070) (j := 5) (by decide +kernel) signs1178 pair1178
    (by decide +kernel) (by unfold Quad.floorTest; decide +kernel) (by decide +kernel)

noncomputable def matrix1178 : List (List (List Table)) := [
  [
    [t449, t487, t383, t349],
    [t461, t347, t419, t313],
    [t449, t353, t331, t317],
    [t397, t443, t367, t379],
    [t383, t443, t433, t421],
    [t353, t379, t313, t317],
    [t433, t331, t373, t383],
    [t389, t443, t409, t347],
    [t353, t409, t389, t479],
    [t487, t311, t337, t389],
    [t479, t397, t449, t379],
    [t479, t449, t353, t313],
    [t467, t353, t443, t439],
    [t397, t359, t431, t313],
    [t409, t349, t367, t311],
    [t419, t359, t461, t373],
    [t383, t313, t439, t347],
    [t353, t331, t373, t389],
    [t449, t317, t313, t349],
    [t439, t373, t463, t449],
    [t479, t379, t401, t389],
    [t467, t397, t359, t419],
    [t421, t461, t359, t419],
    [t397, t457, t383, t479],
    [t467, t443, t383, t479],
    [t449, t433, t379, t431],
    [t467, t317, t419, t443],
    [t383, t419, t439, t359]],
  [
    [t443, t463, t367, t311],
    [t389, t313, t439, t317],
    [t467, t347, t349, t353],
    [t463, t409, t439, t317],
    [t367, t317, t487, t373],
    [t467, t347, t389, t409],
    [t449, t421, t353, t389],
    [t449, t367, t487, t433],
    [t431, t467, t313, t347],
    [t389, t349, t317, t401],
    [t461, t421, t431, t331],
    [t367, t421, t383, t311],
    [t389, t311, t433, t443],
    [t449, t463, t461],
    [t367, t463, t349, t337],
    [t433, t311, t457, t479],
    [t359, t433, t461, t457],
    [t409, t397, t317, t457],
    [t433, t487, t359, t439],
    [t389, t359, t467, t373],
    [t421, t337, t419, t487],
    [t367, t487, t463, t317],
    [t389, t317, t347, t349],
    [t443, t383, t419, t337],
    [t431, t349, t457, t479],
    [t367, t347, t353, t373],
    [t397, t461, t463, t317],
    [t467, t317, t331, t347]]]

theorem checked1178 : wideTest 812123265686261514460290022829671411049301580734950714017371080073462810322643 5 7 37 57 matrix1178 = true := by decide +kernel

theorem core1178 : WideCore 5 7 37 :=
  wide_core (by decide) (by decide) (by decide) (by decide) height1178 checked1178


theorem signs1179 : SignData.shapeSignsWith 5 7 38 [3, 5, 7, 11, 19, 31] = true := by decide +kernel

theorem pair1179 : SmallSat.pairCheck 5 7 38 0 = true := by decide +kernel

theorem height1179 : WideHeight 5 7 38 60 :=
  wideHeight (rounds := 0) (L := 1916) (j := 5) (by decide +kernel) signs1179 pair1179
    (by decide +kernel) (by unfold Quad.floorTest; decide +kernel) (by decide +kernel)

noncomputable def matrix1179 : List (List (List Table)) := [
  [
    [t449, t331, t353, t347],
    [t457, t347, t383, t431],
    [t367, t349, t373, t397],
    [t467, t419, t421, t397],
    [t317, t389, t311, t379],
    [t443, t433, t337, t317],
    [t379, t367, t383, t431],
    [t443, t487, t349, t311],
    [t449, t439, t457, t373],
    [t409, t347, t313, t421],
    [t479, t449, t313, t311],
    [t419, t331, t409, t431],
    [t389, t443, t419, t317],
    [t331, t367, t397, t421],
    [t439, t443, t359, t347],
    [t463, t331, t347, t431],
    [t443, t463, t457, t373],
    [t347, t379, t439, t313],
    [t461, t311, t347, t421],
    [t383, t349, t443, t359],
    [t359, t313, t367, t317],
    [t337, t353, t409, t373],
    [t431, t409, t349, t331],
    [t433, t331, t401, t463],
    [t433, t419, t439, t421],
    [t467, t373, t311, t487],
    [t397, t317, t409, t433],
    [t467, t317, t457, t439],
    [t439, t359, t457, t373]],
  [
    [t449, t331, t461, t353],
    [t463, t443, t389, t467],
    [t409, t419, t373, t349],
    [t389, t331, t439, t401],
    [t439, t367, t461, t317],
    [t419, t359, t389, t313],
    [t349, t353, t331, t311],
    [t487, t479, t353, t433],
    [t359, t397, t389, t349],
    [t461, t311, t337],
    [t389, t349, t479],
    [t421, t367, t379, t331],
    [t433, t383, t463, t313],
    [t383, t421, t389, t373],
    [t401, t359, t379, t373],
    [t467, t421, t311, t347],
    [t401, t317, t443, t419],
    [t463, t487, t337, t353],
    [t487, t317, t359, t383],
    [t479, t313, t439, t457],
    [t397, t337, t467, t311],
    [t443, t409, t317, t457],
    [t397, t419, t367, t337],
    [t311, t347, t313, t317],
    [t443, t389, t359, t347],
    [t443, t337, t317, t409],
    [t409, t419, t457, t439],
    [t373, t439, t467],
    [t349, t431, t383, t421]]]

theorem checked1179 : wideTest 812123265686261514460290022829671411049301580734950714017371080073462810322643 5 7 38 60 matrix1179 = true := by decide +kernel

theorem core1179 : WideCore 5 7 38 :=
  wide_core (by decide) (by decide) (by decide) (by decide) height1179 checked1179


theorem signs1180 : SignData.shapeSignsWith 5 7 39 [3, 5, 7, 13, 17] = true := by decide +kernel

theorem pair1180 : SmallSat.pairCheck 5 7 39 0 = true := by decide +kernel

theorem height1180 : WideHeight 5 7 39 50 :=
  wideHeight (rounds := 0) (L := 2704) (j := 5) (by decide +kernel) signs1180 pair1180
    (by decide +kernel) (by unfold Quad.floorTest; decide +kernel) (by decide +kernel)

noncomputable def matrix1180 : List (List (List Table)) := [
  [
    [t467, t379, t463, t373],
    [t421, t317, t373, t409],
    [t389, t397, t419, t487],
    [t461, t347, t457, t409],
    [t347, t337, t431, t419],
    [t463, t421, t379, t373],
    [t409, t317, t373, t449],
    [t487, t401, t421, t409],
    [t467, t379, t311, t383],
    [t389, t401, t439, t379],
    [t349, t311, t359, t317],
    [t421, t389, t383, t331],
    [t409, t401, t359, t463],
    [t373, t347, t449, t313],
    [t461, t317, t347, t389],
    [t479, t457, t347, t359],
    [t421, t433, t443, t457],
    [t439, t389, t409, t383],
    [t439, t467, t349, t419],
    [t313, t463, t353, t383],
    [t449, t479, t487, t367],
    [t421, t457, t313, t389],
    [t397, t383, t367, t449],
    [t467, t383, t457, t449]],
  [
    [t337, t397, t431, t419],
    [t347, t421, t313, t367],
    [t409, t349, t433, t457],
    [t479, t313, t367, t373],
    [t367, t331, t383],
    [t409, t487, t349, t401],
    [t337, t383, t331, t367],
    [t431, t373, t389, t337],
    [t461, t389, t433, t379],
    [t383, t347, t337, t353],
    [t383, t457, t331, t439],
    [t461, t311, t331, t487],
    [t487, t431, t331, t467],
    [t383, t409, t313, t401],
    [t467, t487, t331, t359],
    [t431, t467, t449, t317],
    [t443, t449, t337, t373],
    [t433, t401, t487, t359],
    [t449, t487, t443, t383],
    [t443, t367, t359, t337],
    [t449, t487, t479, t467],
    [t359, t317, t431, t313],
    [t487, t311, t383, t367],
    [t373, t487, t311, t317]]]

theorem checked1180 : wideTest 812123265686261514460290022829671411049301580734950714017371080073462810322643 5 7 39 50 matrix1180 = true := by decide +kernel

theorem core1180 : WideCore 5 7 39 :=
  wide_core (by decide) (by decide) (by decide) (by decide) height1180 checked1180


end RudinSmall.Plus.Early
