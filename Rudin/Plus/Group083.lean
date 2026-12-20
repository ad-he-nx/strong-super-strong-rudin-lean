module

/- Adapted from Evan Sinclair Smith, Pivot.SmallWideGroup083. The residue lists here cover inclusive window endpoints. -/

public import Rudin.Plus.Tables
public import Rudin.Plus.Sieve

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option maxRecDepth 32000
namespace RudinSmall.Plus.Early
open RudinEC RudinEC.SpanExtra RudinEC.SpanExtra.Shared

theorem signs0391 : SignData.shapeSignsWith 1 29 37 [3, 7, 29, 37] = true := by decide +kernel

theorem pair0391 : SmallSat.pairCheck 1 29 37 0 = true := by decide +kernel

theorem height0391 : WideHeight 1 29 37 54 :=
  wideHeight (rounds := 0) (L := 2284) (j := 5) (by decide +kernel) signs0391 pair0391
    (by decide +kernel) (by unfold Quad.floorTest; decide +kernel) (by decide +kernel)

noncomputable def matrix0391 : List (List (List Table)) := [
  [
    [t467, t431, t337, t311],
    [t487, t449, t389, t457],
    [t383, t347, t461, t433],
    [t449, t397, t409, t367],
    [t383, t379, t349, t419],
    [t479, t457, t461, t367],
    [t433, t419, t467, t347],
    [t397, t457, t461, t449],
    [t311, t317, t433, t347],
    [t379, t401, t463, t373],
    [t449, t479, t337, t439],
    [t349, t379, t313, t461],
    [t389, t311, t349, t353],
    [t467, t347, t431, t457],
    [t419, t487, t313, t331],
    [t317, t367, t419, t383],
    [t479, t461, t457, t443],
    [t379, t317, t449, t331],
    [t431, t467, t433, t349],
    [t439, t337, t421, t443],
    [t479, t331, t463, t347],
    [t431, t463, t419, t311],
    [t463, t359, t409, t397],
    [t487, t311, t389, t409],
    [t367, t337, t461, t389],
    [t479, t419, t349, t409]],
  [
    [t419, t401, t409, t347],
    [t397, t373, t313, t479],
    [t389, t353, t359, t461],
    [t421, t401, t379, t431],
    [t311, t487, t317, t397],
    [t379, t373, t367, t347],
    [t389, t487, t421, t331],
    [t367, t463, t347, t449],
    [t443, t331, t337, t349],
    [t461, t359, t487, t317],
    [t383, t487, t313, t379],
    [t383, t421, t389, t373],
    [t311, t379, t331, t443],
    [t367, t383, t433, t479],
    [t449, t313, t461, t337],
    [t367, t479, t347, t331],
    [t449, t443, t457, t337],
    [t419, t349, t367, t467],
    [t373, t349, t337, t367],
    [t337, t443, t397, t409],
    [t449, t353, t331, t433],
    [t397, t347, t367, t421],
    [t409, t449, t347, t349],
    [t443, t313, t409, t463],
    [t389, t373, t317, t433],
    [t373, t467, t389, t311]]]

theorem checked0391 : wideTest 812123265686261514460290022829671411049301580734950714017371080073462810322643 1 29 37 54 matrix0391 = true := by decide +kernel

theorem core0391 : WideCore 1 29 37 :=
  wide_core (by decide) (by decide) (by decide) (by decide) height0391 checked0391


theorem signs0392 : SignData.shapeSignsWith 1 29 38 [3, 7, 19, 29, 37] = true := by decide +kernel

theorem pair0392 : SmallSat.pairCheck 1 29 38 0 = true := by decide +kernel

theorem height0392 : WideHeight 1 29 38 61 :=
  wideHeight (rounds := 0) (L := 1811) (j := 5) (by decide +kernel) signs0392 pair0392
    (by decide +kernel) (by unfold Quad.floorTest; decide +kernel) (by decide +kernel)

noncomputable def matrix0392 : List (List (List Table)) := [
  [
    [t349, t467, t457, t313],
    [t449, t439, t433, t467],
    [t373, t331, t313, t337],
    [t449, t433, t311, t467],
    [t467, t439, t349, t401],
    [t439, t311, t337, t397],
    [t457, t349, t337, t383],
    [t457, t373, t347, t349],
    [t449, t467, t409, t421],
    [t311, t337, t487, t397],
    [t367, t313, t347, t379],
    [t313, t439, t331, t397],
    [t431, t353, t379, t457],
    [t367, t313, t419, t359],
    [t367, t421, t389, t487],
    [t419, t353, t313, t359],
    [t373, t349, t347, t331],
    [t421, t443, t389, t337],
    [t431, t401, t421, t337],
    [t463, t431, t359, t337],
    [t467, t311, t313, t359],
    [t467, t331, t317, t347],
    [t359, t439, t457, t479],
    [t373, t487, t419, t401],
    [t419, t389, t367, t397],
    [t457, t379, t331, t401],
    [t311, t379, t367, t331],
    [t431, t349, t337, t433],
    [t449, t313, t337, t373],
    [t433, t431, t419, t373]],
  [
    [t461, t317, t383, t313],
    [t359, t419, t383, t313],
    [t443, t439, t409, t433],
    [t373, t461, t449],
    [t389, t311, t331, t349],
    [t463, t443, t367, t373],
    [t397, t317, t467, t349],
    [t359, t463, t353, t383],
    [t389, t367, t349, t401],
    [t443, t373, t409, t337],
    [t461, t373, t379, t389],
    [t463, t349, t337, t331],
    [t401, t311, t467, t359],
    [t419, t311, t383, t359],
    [t359, t349, t389, t461],
    [t373, t421, t439, t313],
    [t379, t439, t337, t479],
    [t367, t461, t359, t397],
    [t367, t463, t359, t331],
    [t419, t433, t331, t463],
    [t461, t487, t331, t383],
    [t449, t349, t401, t331],
    [t463, t331, t359, t367],
    [t467, t431, t421, t311],
    [t373, t461, t443],
    [t449, t487, t353, t367],
    [t349, t457, t353, t397],
    [t397, t337, t433, t317],
    [t383, t379, t389, t397],
    [t487, t383, t439, t311]]]

theorem checked0392 : wideTest 812123265686261514460290022829671411049301580734950714017371080073462810322643 1 29 38 61 matrix0392 = true := by decide +kernel

theorem core0392 : WideCore 1 29 38 :=
  wide_core (by decide) (by decide) (by decide) (by decide) height0392 checked0392


theorem signs0393 : SignData.shapeSignsWith 1 29 39 [3, 5, 7, 13, 19, 29] = true := by decide +kernel

theorem pair0393 : SmallSat.pairCheck 1 29 39 0 = true := by decide +kernel

theorem height0393 : WideHeight 1 29 39 54 :=
  wideHeight (rounds := 0) (L := 2357) (j := 5) (by decide +kernel) signs0393 pair0393
    (by decide +kernel) (by unfold Quad.floorTest; decide +kernel) (by decide +kernel)

noncomputable def matrix0393 : List (List (List Table)) := [
  [
    [t467, t401, t349, t317],
    [t401, t431, t337, t353],
    [t487, t331, t353, t313],
    [t443, t373, t431, t379],
    [t373, t331, t353, t419],
    [t431, t317, t311, t449],
    [t467, t331, t457, t409],
    [t467, t317, t439, t379],
    [t463, t457, t359, t433],
    [t397, t317, t409, t337],
    [t419, t409, t347, t461],
    [t359, t467, t479, t457],
    [t373, t401, t317, t337],
    [t487, t463, t479, t313],
    [t419, t479, t317, t433],
    [t463, t461, t421, t353],
    [t311, t349, t389, t467],
    [t373, t433, t379, t337],
    [t431, t311, t313, t331],
    [t463, t433, t367, t359],
    [t397, t383, t449, t439],
    [t487, t457, t467, t397],
    [t421, t409, t311, t313],
    [t463, t421, t349, t389],
    [t419, t409, t347, t359],
    [t401, t419, t379, t337]],
  [
    [t397, t331, t317, t311],
    [t383, t463, t331, t401],
    [t463, t433, t487, t397],
    [t383, t397, t347],
    [t461, t457, t331, t383],
    [t367, t389, t383, t421],
    [t449, t367, t457, t317],
    [t431, t449, t443, t461],
    [t467, t317, t347, t449],
    [t379, t439, t467],
    [t311, t431, t349, t479],
    [t449, t367, t431, t457],
    [t367, t419, t449, t439],
    [t457, t419, t383, t421],
    [t359, t461, t409, t479],
    [t461, t419, t421, t337],
    [t349, t449, t311, t467],
    [t367, t337, t311, t347],
    [t463, t439, t397, t331],
    [t461, t367, t463],
    [t349, t449, t383],
    [t421, t439, t337, t347],
    [t463, t367, t379, t359],
    [t479, t337, t383, t367],
    [t479, t347, t313, t317],
    [t353, t349, t313, t443]]]

theorem checked0393 : wideTest 812123265686261514460290022829671411049301580734950714017371080073462810322643 1 29 39 54 matrix0393 = true := by decide +kernel

theorem core0393 : WideCore 1 29 39 :=
  wide_core (by decide) (by decide) (by decide) (by decide) height0393 checked0393


theorem signs0394 : SignData.shapeSignsWith 1 30 32 [3, 5, 29, 31] = true := by decide +kernel

theorem pair0394 : SmallSat.pairCheck 1 30 32 0 = true := by decide +kernel

theorem height0394 : WideHeight 1 30 32 60 :=
  wideHeight (rounds := 0) (L := 1908) (j := 5) (by decide +kernel) signs0394 pair0394
    (by decide +kernel) (by unfold Quad.floorTest; decide +kernel) (by decide +kernel)

noncomputable def matrix0394 : List (List (List Table)) := [
  [
    [t487, t359, t379, t421],
    [t431, t379, t347, t317],
    [t397, t461, t359, t383],
    [t401, t367, t439, t379],
    [t479, t421, t373, t347],
    [t461, t401, t313, t487],
    [t449, t457, t401, t331],
    [t383, t401, t311, t347],
    [t487, t401, t313, t383],
    [t389, t463, t313, t383],
    [t433, t461, t331, t311],
    [t433, t347, t421, t463],
    [t337, t433, t389, t311],
    [t461, t401, t379, t443],
    [t367, t311, t401, t373],
    [t401, t467, t317, t379],
    [t487, t347, t379, t337],
    [t311, t347, t431, t401],
    [t401, t379, t311, t487],
    [t311, t347, t389, t401],
    [t383, t331, t313, t349],
    [t479, t431, t317, t349],
    [t379, t461, t331, t373],
    [t431, t317, t421, t467],
    [t379, t457, t311, t397],
    [t461, t397, t379, t479],
    [t373, t401, t421, t331],
    [t449, t401, t317, t367],
    [t439, t389, t331, t347]],
  [
    [t367, t373, t457, t421],
    [t359, t331, t311, t389],
    [t379, t347, t409, t449],
    [t389, t433, t421, t383],
    [t449, t431, t443, t383],
    [t421, t409, t331, t373],
    [t449, t457, t367, t421],
    [t353, t457, t313, t311],
    [t467, t337, t457, t311],
    [t419, t463, t317, t421],
    [t463, t461, t331, t383],
    [t479, t317, t443, t379],
    [t449, t379, t397, t353],
    [t409, t347, t373, t317],
    [t389, t373, t317, t379],
    [t463, t379, t347, t431],
    [t463, t367, t389, t349],
    [t467, t433, t317, t313],
    [t359, t347, t317, t431],
    [t443, t317, t359, t457],
    [t449, t431, t457, t487],
    [t367, t337, t311, t467],
    [t449, t311, t373, t313],
    [t347, t353, t409, t359],
    [t331, t317, t353, t313],
    [t431, t373, t349, t311],
    [t373, t449, t353, t463],
    [t331, t419, t449, t353],
    [t313, t373, t443, t383]],
  [
    [t431, t347, t379, t487],
    [t389, t379, t421, t397],
    [t457, t479, t419, t373],
    [t467, t389, t353, t409],
    [t353, t389, t449, t487],
    [t439, t397, t311, t431],
    [t463, t409, t313, t337],
    [t419, t449, t337],
    [t439, t397, t347],
    [t347, t467, t449, t337],
    [t313, t443, t311, t317],
    [t397, t347, t313, t367],
    [t449, t463, t337],
    [t457, t439, t367, t389],
    [t379, t353, t373, t359],
    [t317, t439, t373, t457],
    [t461, t383, t389, t349],
    [t311, t347, t433, t431],
    [t449, t439, t401],
    [t311, t443, t467, t359],
    [t431, t439, t317, t331],
    [t433, t401, t421],
    [t439, t479, t313, t359],
    [t433, t317, t397],
    [t337, t457, t313, t443],
    [t439, t409, t337, t311],
    [t461, t409, t401, t353],
    [t359, t487, t461, t419],
    [t389, t439, t457, t353]]]

theorem checked0394 : wideTest 812123265686261514460290022829671411049301580734950714017371080073462810322643 1 30 32 60 matrix0394 = true := by decide +kernel

theorem core0394 : WideCore 1 30 32 :=
  wide_core (by decide) (by decide) (by decide) (by decide) height0394 checked0394


theorem signs0395 : SignData.shapeSignsWith 1 30 33 [3, 5, 11, 29] = true := by decide +kernel

theorem pair0395 : SmallSat.pairCheck 1 30 33 0 = true := by decide +kernel

theorem height0395 : WideHeight 1 30 33 68 :=
  wideHeight (rounds := 0) (L := 1497) (j := 5) (by decide +kernel) signs0395 pair0395
    (by decide +kernel) (by unfold Quad.floorTest; decide +kernel) (by decide +kernel)

noncomputable def matrix0395 : List (List (List Table)) := [
  [
    [t379, t317, t439, t347],
    [t383, t359, t439, t443],
    [t347, t419, t359, t313],
    [t419, t337, t331, t313],
    [t439, t349, t311, t379],
    [t467, t457, t337, t313],
    [t487, t389, t439, t311],
    [t311, t433, t463, t347],
    [t461, t463, t397, t409],
    [t409, t367, t331, t353],
    [t397, t409, t367, t431],
    [t487, t331, t457, t311],
    [t409, t449, t457, t463],
    [t373, t461, t337, t331],
    [t311, t389, t383, t353],
    [t461, t449, t359, t379],
    [t487, t313, t331, t433],
    [t409, t433, t313, t397],
    [t449, t317, t353, t467],
    [t353, t463, t431, t317],
    [t449, t311, t401, t397],
    [t467, t479, t359, t439],
    [t467, t433, t367, t443],
    [t367, t433, t449, t349],
    [t467, t367, t397, t317],
    [t463, t433, t349, t487],
    [t431, t349, t379, t317],
    [t383, t317, t419, t433],
    [t463, t331, t337, t373],
    [t457, t379, t373, t337],
    [t409, t373, t367, t359],
    [t439, t467, t317, t419],
    [t353, t313, t479, t467]],
  [
    [t389, t337, t359, t431],
    [t467, t331, t487, t317],
    [t421, t347, t367, t397],
    [t347, t479, t373, t317],
    [t479, t349, t373, t311],
    [t367, t431, t311, t439],
    [t449, t401, t359, t367],
    [t373, t419, t449, t383],
    [t487, t337, t383, t353],
    [t457, t317, t479, t311],
    [t359, t389, t401, t367],
    [t439, t431, t409, t449],
    [t479, t347, t313, t349],
    [t397, t439, t313, t389],
    [t389, t409, t317, t487],
    [t389, t313, t409, t331],
    [t401, t419, t311, t479],
    [t389, t457, t383, t331],
    [t457, t397, t383, t443],
    [t389, t359, t317, t457],
    [t313, t347, t349, t449],
    [t359, t479, t349, t449],
    [t449, t353, t347, t463],
    [t383, t479, t313, t443],
    [t359, t439, t401, t389],
    [t367, t311, t457, t331],
    [t419, t349, t457, t359],
    [t461, t421, t439, t443],
    [t419, t331, t359, t443],
    [t463, t383, t439, t353],
    [t439, t337, t457, t389],
    [t479, t313, t337, t443],
    [t409, t317, t467, t479]],
  [
    [t389, t379, t359, t311],
    [t487, t421, t463, t383],
    [t431, t353, t379, t383],
    [t331, t353, t311],
    [t367, t317, t349, t331],
    [t359, t487, t317],
    [t443, t397, t487],
    [t311, t389, t349],
    [t397, t431, t433, t311],
    [t379, t367, t331, t487],
    [t421, t331, t373],
    [t419, t349, t331, t337],
    [t383, t401, t359, t313],
    [t467, t389, t311],
    [t383, t431, t373],
    [t359, t313, t337, t401],
    [t443, t449, t367, t359],
    [t449, t373, t401, t433],
    [t389, t443, t313],
    [t359, t431, t367, t383],
    [t461, t457, t467],
    [t401, t373, t313, t479],
    [t431, t401, t421, t373],
    [t487, t383, t337, t379],
    [t353, t439, t389],
    [t461, t359, t439, t317],
    [t359, t433, t367],
    [t353, t347, t311, t313],
    [t409, t347, t331, t337],
    [t353, t419, t443, t317],
    [t457, t337, t347],
    [t389, t487, t439],
    [t367, t439, t311]]]

theorem checked0395 : wideTest 812123265686261514460290022829671411049301580734950714017371080073462810322643 1 30 33 68 matrix0395 = true := by decide +kernel

theorem core0395 : WideCore 1 30 33 :=
  wide_core (by decide) (by decide) (by decide) (by decide) height0395 checked0395


theorem signs0396 : SignData.shapeSignsWith 1 30 36 [3, 5, 7, 29] = true := by decide +kernel

theorem pair0396 : SmallSat.pairCheck 1 30 36 0 = true := by decide +kernel

theorem height0396 : WideHeight 1 30 36 65 :=
  wideHeight (rounds := 0) (L := 1607) (j := 5) (by decide +kernel) signs0396 pair0396
    (by decide +kernel) (by unfold Quad.floorTest; decide +kernel) (by decide +kernel)

noncomputable def matrix0396 : List (List (List Table)) := [
  [
    [t461, t347, t389, t433],
    [t439, t367, t419, t431],
    [t461, t431, t331, t349],
    [t311, t409, t367, t353],
    [t463, t311, t487, t313],
    [t479, t433, t401, t313],
    [t443, t359, t397, t461],
    [t461, t487, t313, t401],
    [t367, t389, t349, t373],
    [t443, t421, t337, t463],
    [t457, t449, t419, t311],
    [t487, t443, t379, t389],
    [t479, t487, t419, t317],
    [t439, t419, t409, t383],
    [t311, t431, t449, t373],
    [t439, t311, t457, t367],
    [t433, t439, t313, t383],
    [t487, t443, t313, t311],
    [t389, t461, t353, t409],
    [t431, t347, t449, t401],
    [t433, t467, t317, t389],
    [t373, t389, t317, t367],
    [t479, t401, t443, t463],
    [t431, t379, t449, t373],
    [t463, t487, t349, t347],
    [t431, t397, t347, t311],
    [t353, t457, t349, t433],
    [t461, t337, t347, t313],
    [t439, t419, t359, t313],
    [t353, t389, t433, t317],
    [t461, t443, t373, t409],
    [t457, t317, t397, t479]],
  [
    [t479, t467, t347, t353],
    [t457, t313, t379, t419],
    [t373, t401, t421, t433],
    [t431, t487, t349, t397],
    [t353, t401, t379, t397],
    [t347, t359, t449, t409],
    [t379, t409, t439, t389],
    [t439, t431, t449, t337],
    [t379, t347, t383, t397],
    [t431, t433, t311, t347],
    [t479, t421, t359, t449],
    [t397, t383, t401, t419],
    [t443, t317, t353, t337],
    [t419, t347, t353, t409],
    [t479, t409, t419, t397],
    [t353, t373, t431, t449],
    [t449, t401, t317, t313],
    [t419, t373, t389, t401],
    [t467, t373, t457, t311],
    [t479, t359, t449, t379],
    [t449, t461, t353, t389],
    [t397, t443, t479, t463],
    [t433, t449, t487, t479],
    [t379, t353, t359, t421],
    [t467, t419, t383, t337],
    [t379, t461, t317, t367],
    [t383, t419, t401, t311],
    [t449, t439, t443, t373],
    [t353, t337, t443, t317],
    [t337, t359, t419, t421],
    [t431, t337, t313, t419],
    [t401, t439, t487, t457]],
  [
    [t359, t449, t353, t317],
    [t311, t463, t439, t313],
    [t367, t373, t347],
    [t389, t349, t479],
    [t383, t353, t443, t401],
    [t367, t313, t311],
    [t337, t421, t347, t379],
    [t443, t373, t353],
    [t433, t421, t487, t383],
    [t359, t419, t479, t367],
    [t367, t337, t397],
    [t367, t397, t467],
    [t419, t337, t431],
    [t467, t409, t313, t389],
    [t463, t401, t337, t347],
    [t419, t487, t383],
    [t367, t373, t419, t463],
    [t311, t331, t313],
    [t419, t409, t353, t389],
    [t383, t389, t347, t421],
    [t367, t421, t439],
    [t409, t463, t311, t313],
    [t311, t421, t467],
    [t439, t311, t401, t367],
    [t311, t353, t461, t409],
    [t367, t347, t397, t379],
    [t367, t317, t397, t461],
    [t367, t431, t439, t311],
    [t389, t461, t419],
    [t379, t347, t401],
    [t443, t367, t313],
    [t367, t479, t347]]]

theorem checked0396 : wideTest 812123265686261514460290022829671411049301580734950714017371080073462810322643 1 30 36 65 matrix0396 = true := by decide +kernel

theorem core0396 : WideCore 1 30 36 :=
  wide_core (by decide) (by decide) (by decide) (by decide) height0396 checked0396


theorem signs0397 : SignData.shapeSignsWith 1 30 37 [3, 5, 7, 29, 37] = true := by decide +kernel

theorem pair0397 : SmallSat.pairCheck 1 30 37 0 = true := by decide +kernel

theorem height0397 : WideHeight 1 30 37 76 :=
  wideHeight (rounds := 0) (L := 1200) (j := 5) (by decide +kernel) signs0397 pair0397
    (by decide +kernel) (by unfold Quad.floorTest; decide +kernel) (by decide +kernel)

noncomputable def matrix0397 : List (List (List Table)) := [
  [
    [t431, t433, t359, t331],
    [t443, t383, t373, t367],
    [t383, t449, t457, t397],
    [t383, t479, t337, t349],
    [t359, t313, t439, t419],
    [t419, t487, t317, t337],
    [t439, t409, t397, t421],
    [t449, t311, t443, t353],
    [t457, t461, t359, t397],
    [t487, t331, t433, t311],
    [t373, t401, t347, t353],
    [t487, t461, t467, t439],
    [t457, t359, t347, t433],
    [t443, t449, t419, t331],
    [t461, t383, t479, t421],
    [t479, t373, t443, t401],
    [t467, t317, t421, t337],
    [t433, t311, t349, t383],
    [t439, t467, t311, t461],
    [t433, t373, t461, t467],
    [t479, t359, t347, t367],
    [t479, t443, t467, t349],
    [t431, t367, t479, t331],
    [t487, t383, t439, t347],
    [t409, t367, t379, t383],
    [t401, t373, t419, t449],
    [t431, t313, t311, t409],
    [t401, t467, t311, t359],
    [t353, t419, t409, t313],
    [t449, t337, t467, t479],
    [t449, t347, t487, t457],
    [t457, t331, t383, t433],
    [t467, t487, t359, t337],
    [t419, t353, t443, t313],
    [t487, t467, t479, t433],
    [t449, t397, t433, t337],
    [t433, t317, t311, t373]],
  [
    [t419, t439, t431, t373],
    [t349, t347, t461, t311],
    [t389, t401, t311, t359],
    [t457, t479, t367, t433],
    [t401, t443, t379, t383],
    [t461, t409, t313, t449],
    [t457, t331, t349, t461],
    [t409, t433, t431],
    [t433, t397, t461, t383],
    [t479, t461, t379],
    [t419, t389, t461, t443],
    [t409, t461, t431, t337],
    [t449, t379, t421, t433],
    [t347, t313, t439, t461],
    [t457, t337, t311, t359],
    [t383, t463, t313, t439],
    [t379, t337, t389, t479],
    [t419, t433, t373, t331],
    [t461, t467, t311, t359],
    [t443, t313, t317, t353],
    [t401, t367, t311, t331],
    [t359, t409, t463, t401],
    [t439, t421, t317, t313],
    [t461, t383, t421, t347],
    [t383, t359, t433, t443],
    [t457, t433, t331, t359],
    [t479, t457, t347, t419],
    [t397, t457, t331, t317],
    [t449, t433, t421, t331],
    [t449, t409, t383, t337],
    [t463, t367, t349, t317],
    [t311, t349, t331, t347],
    [t449, t479, t463, t461],
    [t331, t367, t347, t317],
    [t421, t439, t419, t313],
    [t389, t331, t313, t443],
    [t337, t443, t409, t467]]]

theorem checked0397 : wideTest 812123265686261514460290022829671411049301580734950714017371080073462810322643 1 30 37 76 matrix0397 = true := by decide +kernel

theorem core0397 : WideCore 1 30 37 :=
  wide_core (by decide) (by decide) (by decide) (by decide) height0397 checked0397


theorem signs0398 : SignData.shapeSignsWith 1 30 38 [3, 5, 19, 29, 37] = true := by decide +kernel

theorem pair0398 : SmallSat.pairCheck 1 30 38 0 = true := by decide +kernel

theorem height0398 : WideHeight 1 30 38 54 :=
  wideHeight (rounds := 0) (L := 2295) (j := 5) (by decide +kernel) signs0398 pair0398
    (by decide +kernel) (by unfold Quad.floorTest; decide +kernel) (by decide +kernel)

noncomputable def matrix0398 : List (List (List Table)) := [
  [
    [t367, t487, t421, t467],
    [t479, t317, t337, t331],
    [t373, t367, t431, t337],
    [t449, t347, t373, t457],
    [t409, t337, t349, t313],
    [t373, t349, t331, t337],
    [t439, t389, t347, t331],
    [t479, t487, t367, t349],
    [t409, t359, t337, t463],
    [t379, t337, t359, t457],
    [t461, t383, t373, t397],
    [t433, t449, t443, t479],
    [t419, t443, t487, t401],
    [t467, t353, t317, t349],
    [t439, t461, t367, t389],
    [t487, t409, t311, t401],
    [t359, t457, t331, t401],
    [t373, t347, t367, t383],
    [t331, t389, t383, t311],
    [t449, t479, t409, t431],
    [t373, t367, t337, t379],
    [t443, t449, t349, t317],
    [t433, t373, t349, t331],
    [t449, t389, t439, t461],
    [t337, t349, t433, t421],
    [t373, t421, t347, t313]],
  [
    [t449, t421, t383],
    [t317, t421, t311, t379],
    [t433, t449, t317, t359],
    [t419, t463, t367, t353],
    [t461, t431, t487],
    [t349, t367, t331, t443],
    [t383, t421, t431, t353],
    [t379, t317, t311, t337],
    [t449, t367, t383, t431],
    [t397, t421, t449, t379],
    [t401, t389, t347, t421],
    [t431, t367, t349, t359],
    [t433, t431, t421, t349],
    [t389, t313, t337, t347],
    [t401, t383, t479, t317],
    [t457, t353, t467, t337],
    [t461, t347, t487, t313],
    [t389, t383, t487, t311],
    [t443, t317, t487, t431],
    [t419, t457, t353],
    [t443, t389, t449, t467],
    [t383, t439, t311, t467],
    [t379, t359, t373, t349],
    [t479, t421, t467, t349],
    [t367, t431, t457, t331],
    [t409, t479, t349, t397]]]

theorem checked0398 : wideTest 812123265686261514460290022829671411049301580734950714017371080073462810322643 1 30 38 54 matrix0398 = true := by decide +kernel

theorem core0398 : WideCore 1 30 38 :=
  wide_core (by decide) (by decide) (by decide) (by decide) height0398 checked0398


end RudinSmall.Plus.Early
