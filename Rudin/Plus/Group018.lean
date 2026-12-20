module

/- Adapted from Evan Sinclair Smith, Pivot.SmallWideGroup018. The residue lists here cover inclusive window endpoints. -/

public import Rudin.Plus.Tables
public import Rudin.Plus.Sieve

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option maxRecDepth 32000
namespace RudinSmall.Plus.Early
open RudinEC RudinEC.SpanExtra RudinEC.SpanExtra.Shared

theorem signs0048 : SignData.shapeSignsWith 1 3 38 [3, 5, 7, 19, 37] = true := by decide +kernel

theorem pair0048 : SmallSat.pairCheck 1 3 38 0 = true := by decide +kernel

theorem height0048 : WideHeight 1 3 38 60 :=
  wideHeight (rounds := 0) (L := 1912) (j := 5) (by decide +kernel) signs0048 pair0048
    (by decide +kernel) (by unfold Quad.floorTest; decide +kernel) (by decide +kernel)

noncomputable def matrix0048 : List (List (List Table)) := [
  [
    [t419, t467, t347, t353],
    [t439, t367, t353, t461],
    [t367, t373, t353, t419],
    [t479, t367, t313, t421],
    [t439, t347, t443, t457],
    [t359, t443, t373, t409],
    [t449, t359, t313, t317],
    [t449, t479, t353, t389],
    [t439, t359, t419, t389],
    [t359, t461, t313, t331],
    [t467, t479, t421, t373],
    [t433, t439, t461, t401],
    [t347, t397, t439, t449],
    [t461, t313, t337, t449],
    [t461, t401, t349, t397],
    [t461, t383, t487, t439],
    [t449, t367, t397, t347],
    [t439, t401, t347, t379],
    [t487, t337, t373, t349],
    [t401, t317, t373, t367],
    [t467, t311, t409, t397],
    [t353, t317, t373, t439],
    [t467, t433, t359, t367],
    [t467, t401, t331, t433],
    [t419, t457, t421, t311],
    [t389, t359, t373, t331],
    [t487, t439, t397, t401],
    [t487, t409, t421, t347],
    [t461, t479, t383, t487]],
  [
    [t409, t419, t317, t347],
    [t419, t401, t331, t379],
    [t317, t383, t433, t397],
    [t367, t389, t331],
    [t409, t421, t389, t337],
    [t439, t367, t311, t353],
    [t383, t431, t373, t479],
    [t373, t401, t457, t461],
    [t461, t397, t367, t313],
    [t461, t389, t367],
    [t457, t317, t337, t367],
    [t439, t409, t443, t467],
    [t433, t349, t383, t409],
    [t359, t419, t439, t487],
    [t439, t313, t397, t431],
    [t419, t349, t313, t337],
    [t389, t379, t359, t367],
    [t479, t449, t457],
    [t449, t349, t389, t431],
    [t461, t449, t337, t421],
    [t461, t433, t349, t313],
    [t419, t383, t449, t401],
    [t359, t439, t431, t421],
    [t383, t421, t313, t419],
    [t383, t433, t487, t457],
    [t467, t409, t311, t359],
    [t439, t383, t397, t317],
    [t347, t433, t409, t467],
    [t397, t467, t379, t311]]]

theorem checked0048 : wideTest 812123265686261514460290022829671411049301580734950714017371080073462810322643 1 3 38 60 matrix0048 = true := by decide +kernel

theorem core0048 : WideCore 1 3 38 :=
  wide_core (by decide) (by decide) (by decide) (by decide) height0048 checked0048


theorem signs0049 : SignData.shapeSignsWith 1 3 39 [3, 13, 19] = true := by decide +kernel

theorem pair0049 : SmallSat.pairCheck 1 3 39 0 = true := by decide +kernel

theorem height0049 : WideHeight 1 3 39 50 :=
  wideHeight (rounds := 0) (L := 2700) (j := 5) (by decide +kernel) signs0049 pair0049
    (by decide +kernel) (by unfold Quad.floorTest; decide +kernel) (by decide +kernel)

noncomputable def matrix0049 : List (List (List Table)) := [
  [
    [t409, t383, t373, t313],
    [t419, t311, t467, t359],
    [t313, t353, t373, t383],
    [t359, t457, t439, t353],
    [t421, t349, t431, t443],
    [t421, t431, t379, t313],
    [t449, t409, t337, t353],
    [t389, t467, t313, t349],
    [t467, t337, t431, t419],
    [t367, t331, t421, t439],
    [t487, t449, t443, t347],
    [t463, t383, t367, t313],
    [t419, t347, t463, t337],
    [t311, t313, t467, t389],
    [t431, t439, t349, t461],
    [t313, t467, t439, t421],
    [t439, t347, t383, t311],
    [t419, t331, t457, t311],
    [t397, t367, t317, t373],
    [t367, t443, t457, t359],
    [t421, t359, t379, t409],
    [t461, t311, t431, t419],
    [t311, t313, t367, t337],
    [t347, t337, t409, t353]],
  [
    [t389, t487, t353, t421],
    [t461, t349, t479, t433],
    [t367, t379, t419, t347],
    [t431, t419, t439, t383],
    [t383, t409, t311, t397],
    [t463, t379, t317, t421],
    [t383, t419, t331, t317],
    [t367, t313, t331, t373],
    [t463, t311, t349, t457],
    [t347, t373, t349, t331],
    [t313, t379, t397, t431],
    [t347, t443, t397, t479],
    [t461, t421, t439, t317],
    [t383, t463, t311, t367],
    [t439, t349, t389, t317],
    [t367, t443, t479, t397],
    [t397, t317, t431, t373],
    [t431, t467, t397, t353],
    [t311, t389, t409, t331],
    [t449, t443, t359, t461],
    [t443, t379, t449, t433],
    [t397, t353, t449, t317],
    [t419, t389, t373, t331],
    [t419, t311, t389, t409]]]

theorem checked0049 : wideTest 812123265686261514460290022829671411049301580734950714017371080073462810322643 1 3 39 50 matrix0049 = true := by decide +kernel

theorem core0049 : WideCore 1 3 39 :=
  wide_core (by decide) (by decide) (by decide) (by decide) height0049 checked0049


theorem signs0050 : SignData.shapeSignsWith 1 3 40 [3, 5, 13, 37] = true := by decide +kernel

theorem pair0050 : SmallSat.pairCheck 1 3 40 0 = true := by decide +kernel

theorem height0050 : WideHeight 1 3 40 62 :=
  wideHeight (rounds := 0) (L := 1801) (j := 5) (by decide +kernel) signs0050 pair0050
    (by decide +kernel) (by unfold Quad.floorTest; decide +kernel) (by decide +kernel)

noncomputable def matrix0050 : List (List (List Table)) := [
  [
    [t461, t443, t439, t467],
    [t347, t359, t401, t379],
    [t409, t457, t449, t313],
    [t367, t401, t349, t463],
    [t439, t337, t487, t389],
    [t397, t317, t479, t367],
    [t359, t347, t337, t311],
    [t457, t359, t467, t409],
    [t409, t347, t443, t389],
    [t359, t439, t317, t383],
    [t449, t433, t461, t353],
    [t349, t353, t359, t313],
    [t419, t457, t367, t379],
    [t479, t353, t439, t421],
    [t457, t383, t433, t397],
    [t461, t331, t457, t431],
    [t479, t353, t313, t401],
    [t463, t347, t397, t313],
    [t397, t359, t463, t421],
    [t419, t467, t401, t431],
    [t379, t331, t421, t457],
    [t409, t421, t313, t311],
    [t433, t467, t347, t421],
    [t463, t401, t379, t439],
    [t311, t409, t349, t419],
    [t443, t379, t353, t311],
    [t461, t443, t479, t467],
    [t443, t367, t409, t349],
    [t419, t463, t389, t383],
    [t443, t463, t389, t401]],
  [
    [t367, t467, t379, t313],
    [t349, t463, t337, t359],
    [t421, t457, t443, t367],
    [t389, t337, t463, t457],
    [t383, t409, t401],
    [t449, t379, t439, t421],
    [t463, t317, t389, t409],
    [t487, t421, t347, t367],
    [t421, t467, t359, t419],
    [t347, t373, t479, t419],
    [t479, t331, t457, t347],
    [t467, t347, t311, t409],
    [t397, t313, t359, t337],
    [t461, t353, t467, t359],
    [t379, t337, t463, t397],
    [t457, t397, t419, t433],
    [t359, t467, t409, t487],
    [t337, t479, t349, t347],
    [t461, t349, t463, t433],
    [t479, t461, t347, t367],
    [t433, t397, t389, t311],
    [t463, t401, t317, t421],
    [t479, t331, t487, t353],
    [t443, t487, t313],
    [t449, t379, t401, t359],
    [t367, t443, t313, t359],
    [t463, t419, t421, t383],
    [t359, t347, t409, t419],
    [t397, t443, t467, t401],
    [t457, t449, t349]]]

theorem checked0050 : wideTest 812123265686261514460290022829671411049301580734950714017371080073462810322643 1 3 40 62 matrix0050 = true := by decide +kernel

theorem core0050 : WideCore 1 3 40 :=
  wide_core (by decide) (by decide) (by decide) (by decide) height0050 checked0050


theorem signs0051 : SignData.shapeSignsWith 1 3 41 [3, 5, 19, 41] = true := by decide +kernel

theorem pair0051 : SmallSat.pairCheck 1 3 41 0 = true := by decide +kernel

theorem height0051 : WideHeight 1 3 41 50 :=
  wideHeight (rounds := 0) (L := 2737) (j := 5) (by decide +kernel) signs0051 pair0051
    (by decide +kernel) (by unfold Quad.floorTest; decide +kernel) (by decide +kernel)

noncomputable def matrix0051 : List (List (List Table)) := [
  [
    [t311, t449, t409, t397],
    [t479, t311, t431, t467],
    [t479, t389, t461, t349],
    [t439, t311, t461, t457],
    [t443, t373, t337, t463],
    [t373, t433, t419, t439],
    [t409, t317, t463, t349],
    [t383, t431, t397, t389],
    [t457, t347, t439, t349],
    [t449, t421, t431, t311],
    [t463, t337, t443, t373],
    [t439, t379, t463, t457],
    [t397, t383, t359, t313],
    [t439, t467, t353, t331],
    [t463, t317, t313, t367],
    [t439, t379, t463, t457],
    [t409, t331, t433, t389],
    [t337, t389, t457, t463],
    [t353, t457, t373, t383],
    [t467, t449, t457, t347],
    [t449, t443, t463, t389],
    [t311, t401, t397, t419],
    [t347, t433, t487, t367],
    [t401, t373, t331, t487]],
  [
    [t461, t331, t349, t439],
    [t409, t347, t397, t421],
    [t433, t401, t479, t313],
    [t461, t373, t443, t349],
    [t359, t383, t457, t461],
    [t433, t419, t479],
    [t487, t457, t311, t401],
    [t457, t331, t421, t353],
    [t367, t373, t353, t487],
    [t487, t389, t349, t461],
    [t401, t439, t467, t311],
    [t383, t457, t349],
    [t487, t313, t467, t379],
    [t431, t367, t439, t457],
    [t389, t467, t337, t421],
    [t389, t337, t313, t331],
    [t373, t463, t433, t331],
    [t439, t461, t479, t359],
    [t467, t337, t457, t379],
    [t409, t331, t461, t317],
    [t479, t439, t317, t359],
    [t463, t317, t457, t461],
    [t467, t431, t401, t349],
    [t389, t317, t311, t331]]]

theorem checked0051 : wideTest 812123265686261514460290022829671411049301580734950714017371080073462810322643 1 3 41 50 matrix0051 = true := by decide +kernel

theorem core0051 : WideCore 1 3 41 :=
  wide_core (by decide) (by decide) (by decide) (by decide) height0051 checked0051


end RudinSmall.Plus.Early
