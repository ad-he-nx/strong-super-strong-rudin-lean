module

/- Adapted from Evan Sinclair Smith, Pivot.SmallWideGroup025. The residue lists here cover inclusive window endpoints. -/

public import Rudin.Plus.Tables
public import Rudin.Plus.Sieve

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option maxRecDepth 32000
namespace RudinSmall.Plus.Early
open RudinEC RudinEC.SpanExtra RudinEC.SpanExtra.Shared

theorem signs0072 : SignData.shapeSignsWith 1 4 35 [3, 5, 7, 17, 31] = true := by decide +kernel

theorem pair0072 : SmallSat.pairCheck 1 4 35 0 = true := by decide +kernel

theorem height0072 : WideHeight 1 4 35 57 :=
  wideHeight (rounds := 0) (L := 2097) (j := 5) (by decide +kernel) signs0072 pair0072
    (by decide +kernel) (by unfold Quad.floorTest; decide +kernel) (by decide +kernel)

noncomputable def matrix0072 : List (List (List Table)) := [
  [
    [t479, t409, t463, t389],
    [t461, t449, t409, t313],
    [t409, t331, t367, t373],
    [t479, t389, t449, t397],
    [t401, t383, t487, t397],
    [t461, t347, t397, t317],
    [t397, t347, t467, t311],
    [t379, t433, t439, t461],
    [t461, t467, t431, t317],
    [t479, t487, t419, t317],
    [t419, t383, t337, t317],
    [t433, t457, t337, t461],
    [t479, t389, t461, t317],
    [t467, t311, t457, t317],
    [t487, t373, t383, t317],
    [t479, t347, t397, t383],
    [t397, t449, t463, t331],
    [t421, t353, t313, t401],
    [t479, t409, t367, t313],
    [t401, t419, t397, t337],
    [t487, t457, t317, t419],
    [t359, t331, t383, t397],
    [t457, t449, t311, t337],
    [t367, t313, t311, t359],
    [t479, t443, t367, t373],
    [t409, t389, t317, t419],
    [t379, t479, t367, t401],
    [t479, t379, t461, t421]],
  [
    [t439, t349, t433, t347],
    [t419, t463, t397, t409],
    [t389, t421, t313, t359],
    [t383, t349, t313, t353],
    [t431, t419, t433, t461],
    [t397, t449, t433, t313],
    [t389, t421, t439, t419],
    [t487, t457, t463, t431],
    [t383, t457, t433, t367],
    [t443, t461, t439, t317],
    [t457, t359, t337, t467],
    [t397, t367, t313, t419],
    [t349, t317, t311, t367],
    [t389, t421, t359, t311],
    [t461, t449, t353, t379],
    [t457, t337, t383, t439],
    [t443, t383, t359, t449],
    [t383, t397, t353, t331],
    [t349, t353, t389, t317],
    [t367, t431, t353, t313],
    [t461, t443, t317, t397],
    [t367, t349, t337, t457],
    [t383, t461, t367, t431],
    [t409, t353, t419, t317],
    [t389, t311, t349, t379],
    [t479, t367, t467, t383],
    [t457, t313, t331, t449],
    [t349, t457, t347, t421]],
  [
    [t367, t463, t311, t401],
    [t379, t449, t443],
    [t431, t443, t401, t419],
    [t311, t373, t349, t421],
    [t383, t367, t431],
    [t383, t433, t347, t331],
    [t383, t467, t487],
    [t383, t421, t311, t389],
    [t443, t367, t373, t433],
    [t463, t467, t373],
    [t463, t397, t409, t433],
    [t443, t373, t433, t401],
    [t457, t487, t421, t349],
    [t487, t367, t419],
    [t431, t317, t487],
    [t419, t373, t367, t359],
    [t337, t421, t379, t373],
    [t419, t439, t461],
    [t383, t317, t421],
    [t383, t439, t337, t449],
    [t383, t409, t311, t359],
    [t383, t331, t367],
    [t461, t331, t379, t433],
    [t409, t331, t337, t317],
    [t443, t421, t337, t409],
    [t313, t463, t337, t449],
    [t367, t401, t439, t467],
    [t463, t421, t313]]]

theorem checked0072 : wideTest 812123265686261514460290022829671411049301580734950714017371080073462810322643 1 4 35 57 matrix0072 = true := by decide +kernel

theorem core0072 : WideCore 1 4 35 :=
  wide_core (by decide) (by decide) (by decide) (by decide) height0072 checked0072


theorem signs0073 : SignData.shapeSignsWith 1 4 40 [3, 5, 13] = true := by decide +kernel

theorem pair0073 : SmallSat.pairCheck 1 4 40 0 = true := by decide +kernel

theorem height0073 : WideHeight 1 4 40 50 :=
  wideHeight (rounds := 0) (L := 2711) (j := 5) (by decide +kernel) signs0073 pair0073
    (by decide +kernel) (by unfold Quad.floorTest; decide +kernel) (by decide +kernel)

noncomputable def matrix0073 : List (List (List Table)) := [
  [
    [t419, t439, t421, t359],
    [t479, t487, t359, t461],
    [t443, t397, t337, t389],
    [t461, t349, t439, t359],
    [t419, t331, t383, t313],
    [t359, t373, t389, t367],
    [t311, t461, t433, t317],
    [t439, t349, t433, t373],
    [t431, t311, t349, t379],
    [t409, t337, t397, t313],
    [t367, t353, t337, t313],
    [t487, t419, t461, t431],
    [t383, t379, t463, t443],
    [t383, t367, t331, t347],
    [t461, t379, t359, t431],
    [t433, t353, t457, t311],
    [t359, t367, t331, t349],
    [t311, t347, t313, t433],
    [t347, t337, t397, t419],
    [t311, t379, t367, t433],
    [t479, t461, t463, t379],
    [t449, t311, t367, t461],
    [t433, t331, t337, t461],
    [t461, t487, t349, t439]],
  [
    [t349, t421, t401, t313],
    [t311, t353, t461, t347],
    [t367, t389, t337, t449],
    [t419, t349, t421, t347],
    [t439, t463, t317],
    [t439, t401, t349, t461],
    [t457, t367, t373, t331],
    [t463, t317, t359, t389],
    [t487, t397, t461, t463],
    [t311, t463, t347, t389],
    [t383, t397, t359, t367],
    [t457, t331, t353, t433],
    [t379, t373, t347, t467],
    [t443, t487, t317, t311],
    [t311, t397, t373, t433],
    [t389, t421, t433, t461],
    [t457, t439, t347, t317],
    [t397, t317, t311, t421],
    [t449, t317, t419, t421],
    [t419, t443, t337, t389],
    [t389, t331, t349, t401],
    [t439, t347, t331, t367],
    [t311, t431, t379, t433],
    [t431, t463, t331, t389]]]

theorem checked0073 : wideTest 812123265686261514460290022829671411049301580734950714017371080073462810322643 1 4 40 50 matrix0073 = true := by decide +kernel

theorem core0073 : WideCore 1 4 40 :=
  wide_core (by decide) (by decide) (by decide) (by decide) height0073 checked0073


end RudinSmall.Plus.Early
