module

/- Adapted from Evan Sinclair Smith, Pivot.SmallWideGroup009. The residue lists here cover inclusive window endpoints. -/

public import Rudin.Plus.Tables
public import Rudin.Plus.Sieve

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option maxRecDepth 32000
namespace RudinSmall.Plus.Early
open RudinEC RudinEC.SpanExtra RudinEC.SpanExtra.Shared

theorem signs0023 : SignData.shapeSignsWith 1 2 33 [3, 11, 31] = true := by decide +kernel

theorem pair0023 : SmallSat.pairCheck 1 2 33 0 = true := by decide +kernel

theorem height0023 : WideHeight 1 2 33 57 :=
  wideHeight (rounds := 0) (L := 2068) (j := 5) (by decide +kernel) signs0023 pair0023
    (by decide +kernel) (by unfold Quad.floorTest; decide +kernel) (by decide +kernel)

noncomputable def matrix0023 : List (List (List Table)) := [
  [
    [t443, t313, t461, t397],
    [t433, t349, t419, t439],
    [t467, t401, t367, t379],
    [t449, t331, t311, t347],
    [t409, t347, t353, t467],
    [t401, t359, t349, t461],
    [t367, t347, t389, t449],
    [t401, t443, t331, t359],
    [t479, t331, t397, t443],
    [t463, t349, t313, t347],
    [t461, t439, t401, t379],
    [t433, t331, t337, t349],
    [t367, t421, t349, t419],
    [t433, t419, t479, t379],
    [t419, t421, t449, t433],
    [t311, t401, t487, t433],
    [t367, t383, t349, t337],
    [t467, t313, t347, t337],
    [t397, t331, t409, t347],
    [t449, t313, t353, t311],
    [t433, t347, t401, t367],
    [t419, t337, t331, t367],
    [t311, t461, t373, t409],
    [t409, t479, t439, t331],
    [t349, t311, t479, t331],
    [t461, t313, t401, t353],
    [t463, t349, t461, t311],
    [t433, t401, t409, t311]],
  [
    [t487, t397, t433, t383],
    [t461, t431, t313, t379],
    [t311, t353, t373],
    [t487, t439, t373, t379],
    [t487, t433, t461, t449],
    [t409, t487, t479, t317],
    [t331, t337, t449, t401],
    [t479, t463, t461, t457],
    [t487, t359, t461, t311],
    [t487, t347, t439, t311],
    [t337, t443, t409, t379],
    [t347, t389, t443, t353],
    [t379, t463, t397, t331],
    [t421, t463, t311, t317],
    [t337, t389, t467, t349],
    [t419, t463, t461, t359],
    [t311, t439, t467, t433],
    [t461, t353, t337, t313],
    [t461, t347, t433, t487],
    [t487, t439, t421],
    [t479, t337, t349, t487],
    [t349, t379, t431, t397],
    [t439, t397, t487, t409],
    [t487, t337, t397, t431],
    [t419, t337, t409, t467],
    [t379, t353, t397, t311],
    [t379, t433, t461, t419],
    [t379, t449, t389, t439]],
  [
    [t461, t313, t401],
    [t331, t479, t457, t337],
    [t457, t313, t487, t311],
    [t353, t337, t317, t479],
    [t431, t457, t337, t313],
    [t313, t379, t331, t421],
    [t431, t419, t373, t311],
    [t367, t439, t419, t443],
    [t431, t331, t439, t433],
    [t439, t313, t347, t311],
    [t443, t419, t463],
    [t349, t353, t479, t449],
    [t461, t311, t443, t401],
    [t467, t331, t347, t439],
    [t479, t397, t457, t433],
    [t311, t467, t443],
    [t313, t347, t311, t373],
    [t457, t331, t479, t431],
    [t433, t397, t409, t467],
    [t397, t439, t409, t457],
    [t419, t367, t347],
    [t313, t379, t373, t401],
    [t311, t479, t487],
    [t431, t449, t433, t331],
    [t313, t353, t461],
    [t431, t439, t463, t311],
    [t397, t347, t401, t449],
    [t439, t421, t353, t419]]]

theorem checked0023 : wideTest 812123265686261514460290022829671411049301580734950714017371080073462810322643 1 2 33 57 matrix0023 = true := by decide +kernel

theorem core0023 : WideCore 1 2 33 :=
  wide_core (by decide) (by decide) (by decide) (by decide) height0023 checked0023


theorem signs0024 : SignData.shapeSignsWith 1 2 36 [3, 5, 7, 17] = true := by decide +kernel

theorem pair0024 : SmallSat.pairCheck 1 2 36 0 = true := by decide +kernel

theorem height0024 : WideHeight 1 2 36 50 :=
  wideHeight (rounds := 0) (L := 2645) (j := 5) (by decide +kernel) signs0024 pair0024
    (by decide +kernel) (by unfold Quad.floorTest; decide +kernel) (by decide +kernel)

noncomputable def matrix0024 : List (List (List Table)) := [
  [
    [t449, t359, t409, t419],
    [t401, t383, t347, t449],
    [t367, t431, t331, t353],
    [t433, t367, t337, t487],
    [t311, t349, t461, t487],
    [t409, t383, t337, t449],
    [t421, t383, t311, t401],
    [t379, t313, t433, t421],
    [t461, t439, t379, t401],
    [t461, t463, t359, t373],
    [t449, t479, t367, t443],
    [t439, t349, t337, t317],
    [t431, t479, t359, t389],
    [t331, t487, t337, t463],
    [t457, t313, t317, t337],
    [t449, t359, t479, t367],
    [t311, t379, t353, t467],
    [t467, t383, t337, t379],
    [t397, t479, t347, t421],
    [t311, t421, t373, t379],
    [t439, t479, t367, t373],
    [t449, t461, t397, t409],
    [t379, t383, t397, t337],
    [t433, t421, t439, t479]],
  [
    [t479, t463, t373, t433],
    [t379, t419, t349, t487],
    [t461, t317, t439, t359],
    [t457, t479, t383, t433],
    [t389, t409, t449, t467],
    [t479, t401, t443, t359],
    [t449, t383, t421, t431],
    [t359, t331, t433, t397],
    [t463, t421, t419, t317],
    [t433, t379, t449, t359],
    [t457, t349, t467, t317],
    [t467, t421, t443, t383],
    [t367, t487, t457, t349],
    [t379, t349, t487, t331],
    [t467, t409, t461, t389],
    [t457, t349, t409, t383],
    [t397, t373, t457, t389],
    [t367, t331, t433, t461],
    [t379, t373, t467, t421],
    [t383, t397, t443, t353],
    [t373, t467, t367, t313],
    [t373, t439, t409, t397],
    [t479, t401, t433, t409],
    [t461, t443, t487, t439]],
  [
    [t389, t313, t487],
    [t449, t433, t439, t421],
    [t461, t317, t331],
    [t467, t359, t479],
    [t311, t449, t347],
    [t467, t317, t419, t373],
    [t337, t317, t353],
    [t457, t349, t401],
    [t433, t439, t331],
    [t359, t379, t421, t383],
    [t349, t443, t389, t409],
    [t353, t349, t337],
    [t421, t379, t331, t419],
    [t467, t367, t313, t487],
    [t373, t439, t311, t367],
    [t367, t331, t313],
    [t311, t367, t463, t383],
    [t433, t389, t443, t317],
    [t367, t487, t409],
    [t311, t317, t401],
    [t401, t313, t373],
    [t379, t397, t409, t347],
    [t379, t331, t487, t419],
    [t367, t397, t311, t359]]]

theorem checked0024 : wideTest 812123265686261514460290022829671411049301580734950714017371080073462810322643 1 2 36 50 matrix0024 = true := by decide +kernel

theorem core0024 : WideCore 1 2 36 :=
  wide_core (by decide) (by decide) (by decide) (by decide) height0024 checked0024


theorem signs0025 : SignData.shapeSignsWith 1 2 38 [3, 19, 37] = true := by decide +kernel

theorem pair0025 : SmallSat.pairCheck 1 2 38 0 = true := by decide +kernel

theorem height0025 : WideHeight 1 2 38 50 :=
  wideHeight (rounds := 0) (L := 2685) (j := 5) (by decide +kernel) signs0025 pair0025
    (by decide +kernel) (by unfold Quad.floorTest; decide +kernel) (by decide +kernel)

noncomputable def matrix0025 : List (List (List Table)) := [
  [
    [t439, t349, t353, t389],
    [t359, t433, t367, t431],
    [t409, t401, t421, t433],
    [t457, t463, t433, t431],
    [t463, t389, t439, t409],
    [t431, t349, t359, t383],
    [t419, t331, t389, t383],
    [t463, t311, t409, t449],
    [t479, t311, t439, t431],
    [t467, t367, t397, t331],
    [t409, t311, t479, t313],
    [t347, t409, t443, t467],
    [t443, t353, t311, t463],
    [t359, t311, t347, t331],
    [t439, t389, t317, t311],
    [t487, t383, t379, t397],
    [t359, t397, t443, t457],
    [t439, t431, t337, t461],
    [t311, t331, t439, t359],
    [t347, t433, t397, t379],
    [t443, t379, t433, t431],
    [t359, t439, t409, t347],
    [t409, t311, t389, t349],
    [t487, t431, t331, t389]],
  [
    [t367, t359, t331, t431],
    [t463, t347, t313],
    [t367, t349, t433, t311],
    [t367, t359, t317, t313],
    [t457, t479, t467, t463],
    [t461, t383, t317, t443],
    [t401, t379, t311, t389],
    [t439, t359, t443, t433],
    [t367, t421, t443],
    [t449, t443, t373, t409],
    [t367, t349, t433, t421],
    [t479, t449, t337, t421],
    [t461, t409, t431],
    [t367, t389, t409, t449],
    [t397, t421, t331, t487],
    [t461, t433, t313, t439],
    [t367, t347, t317, t419],
    [t419, t359, t331, t317],
    [t461, t347, t337, t431],
    [t419, t337, t397, t311],
    [t419, t421, t401, t331],
    [t461, t439, t419, t331],
    [t457, t313, t479, t409],
    [t397, t359, t443, t461]]]

theorem checked0025 : wideTest 812123265686261514460290022829671411049301580734950714017371080073462810322643 1 2 38 50 matrix0025 = true := by decide +kernel

theorem core0025 : WideCore 1 2 38 :=
  wide_core (by decide) (by decide) (by decide) (by decide) height0025 checked0025


end RudinSmall.Plus.Early
