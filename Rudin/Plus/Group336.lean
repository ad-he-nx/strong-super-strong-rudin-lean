module

/- Adapted from Evan Sinclair Smith, Pivot.SmallWideGroup336. The residue lists here cover inclusive window endpoints. -/

public import Rudin.Plus.Tables
public import Rudin.Plus.Sieve

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option maxRecDepth 32000
namespace RudinSmall.Plus.Early
open RudinEC RudinEC.SpanExtra RudinEC.SpanExtra.Shared

theorem signs2160 : SignData.shapeSignsWith 17 20 38 [3, 5, 7, 17, 19] = true := by decide +kernel

theorem pair2160 : SmallSat.pairCheck 17 20 38 0 = true := by decide +kernel

theorem height2160 : WideHeight 17 20 38 50 :=
  wideHeight (rounds := 0) (L := 2684) (j := 5) (by decide +kernel) signs2160 pair2160
    (by decide +kernel) (by unfold Quad.floorTest; decide +kernel) (by decide +kernel)

noncomputable def matrix2160 : List (List (List Table)) := [
  [
    [t467, t317, t463, t397],
    [t449, t359, t487, t433],
    [t383, t347, t379, t353],
    [t337, t389, t379, t359],
    [t359, t421, t461, t313],
    [t337, t467, t449, t317],
    [t461, t439, t397, t379],
    [t359, t401, t487, t467],
    [t421, t409, t349, t467],
    [t463, t449, t383, t379],
    [t457, t383, t317, t433],
    [t461, t379, t373, t311],
    [t449, t461, t331, t431],
    [t463, t317, t367, t397],
    [t443, t433, t347, t401],
    [t463, t379, t317, t347],
    [t337, t433, t439, t487],
    [t457, t367, t349, t359],
    [t367, t457, t349, t479],
    [t461, t457, t401, t439],
    [t379, t353, t367, t421],
    [t463, t467, t373, t347],
    [t349, t317, t463, t367],
    [t421, t317, t367, t401]],
  [
    [t347, t409, t457, t331],
    [t331, t337, t317, t311],
    [t373, t379, t419, t313],
    [t331, t359, t313, t433],
    [t373, t397, t389, t457],
    [t461, t479, t457, t439],
    [t373, t463, t331, t401],
    [t397, t443, t439, t409],
    [t461, t463, t467, t449],
    [t431, t373, t347, t401],
    [t461, t467, t383, t331],
    [t433, t317, t389, t353],
    [t443, t433, t449, t419],
    [t461, t317, t373, t467],
    [t449, t389, t349, t337],
    [t409, t311, t449, t389],
    [t457, t347, t431, t449],
    [t313, t383, t431, t467],
    [t433, t421, t331, t359],
    [t443, t409, t313, t439],
    [t373, t443, t383, t313],
    [t349, t373, t421, t353],
    [t373, t487, t461, t317],
    [t353, t373, t337, t443]]]

theorem checked2160 : wideTest 812123265686261514460290022829671411049301580734950714017371080073462810322643 17 20 38 50 matrix2160 = true := by decide +kernel

theorem core2160 : WideCore 17 20 38 :=
  wide_core (by decide) (by decide) (by decide) (by decide) height2160 checked2160


theorem signs2161 : SignData.shapeSignsWith 18 19 38 [3, 5, 19] = true := by decide +kernel

theorem pair2161 : SmallSat.pairCheck 18 19 38 0 = true := by decide +kernel

theorem height2161 : WideHeight 18 19 38 50 :=
  wideHeight (rounds := 0) (L := 2686) (j := 5) (by decide +kernel) signs2161 pair2161
    (by decide +kernel) (by unfold Quad.floorTest; decide +kernel) (by decide +kernel)

noncomputable def matrix2161 : List (List (List Table)) := [
  [
    [t379, t397, t439, t337],
    [t431, t463, t349, t311],
    [t461, t487, t313, t347],
    [t349, t383, t461, t439],
    [t337, t419, t347, t353],
    [t443, t409, t467, t449],
    [t439, t311, t431, t349],
    [t479, t367, t439, t379],
    [t443, t353, t479, t379],
    [t337, t311, t397, t367],
    [t349, t397, t373, t467],
    [t421, t467, t353, t443],
    [t313, t431, t349, t347],
    [t373, t449, t397, t349],
    [t487, t457, t439, t337],
    [t401, t421, t359, t347],
    [t487, t463, t349, t461],
    [t431, t383, t463, t331],
    [t331, t383, t479, t347],
    [t443, t439, t463, t367],
    [t401, t463, t379, t349],
    [t463, t401, t439, t479],
    [t409, t421, t353, t439],
    [t431, t433, t379, t487]],
  [
    [t409, t479, t317, t349],
    [t443, t409, t401, t349],
    [t463, t383, t389, t313],
    [t479, t317, t457, t349],
    [t379, t353, t349, t409],
    [t457, t449, t347, t317],
    [t457, t349, t487, t337],
    [t383, t367, t461, t421],
    [t409, t421, t337, t379],
    [t433, t419, t337, t311],
    [t383, t347, t401, t421],
    [t331, t359, t389, t409],
    [t467, t461, t431, t313],
    [t397, t443, t401, t461],
    [t461, t379, t317, t373],
    [t467, t311, t349, t347],
    [t383, t433, t461, t317],
    [t461, t373, t431, t317],
    [t349, t397, t337, t317],
    [t461, t419, t349, t449],
    [t449, t433, t353, t467],
    [t461, t331, t457, t359],
    [t401, t443, t487, t349],
    [t383, t353, t409, t419]]]

theorem checked2161 : wideTest 812123265686261514460290022829671411049301580734950714017371080073462810322643 18 19 38 50 matrix2161 = true := by decide +kernel

theorem core2161 : WideCore 18 19 38 :=
  wide_core (by decide) (by decide) (by decide) (by decide) height2161 checked2161


theorem signs2162 : SignData.shapeSignsWith 18 20 39 [3, 5, 7, 13, 19] = true := by decide +kernel

theorem pair2162 : SmallSat.pairCheck 18 20 39 0 = true := by decide +kernel

theorem height2162 : WideHeight 18 20 39 50 :=
  wideHeight (rounds := 0) (L := 2704) (j := 5) (by decide +kernel) signs2162 pair2162
    (by decide +kernel) (by unfold Quad.floorTest; decide +kernel) (by decide +kernel)

noncomputable def matrix2162 : List (List (List Table)) := [
  [
    [t433, t311, t487, t379],
    [t431, t337, t331, t359],
    [t449, t349, t401, t461],
    [t463, t401, t317, t397],
    [t419, t347, t317, t383],
    [t383, t461, t487, t311],
    [t379, t367, t479, t373],
    [t353, t449, t467, t487],
    [t461, t431, t347, t463],
    [t349, t479, t311, t431],
    [t419, t337, t389, t383],
    [t337, t313, t467, t373],
    [t461, t337, t401, t449],
    [t359, t467, t313, t347],
    [t461, t313, t367, t331],
    [t449, t379, t439, t311],
    [t349, t461, t373, t383],
    [t463, t409, t401, t443],
    [t389, t347, t353, t449],
    [t461, t383, t313, t337],
    [t359, t449, t353, t463],
    [t367, t359, t383, t467],
    [t359, t331, t373, t349],
    [t419, t443, t311, t479]],
  [
    [t311, t337, t397, t367],
    [t349, t467, t311, t419],
    [t317, t401, t439, t373],
    [t439, t367, t317, t449],
    [t479, t389, t463, t487],
    [t331, t317, t347, t443],
    [t479, t317, t397, t311],
    [t379, t317, t311, t467],
    [t467, t449, t421],
    [t443, t397, t479, t439],
    [t379, t347, t313, t317],
    [t461, t331, t359, t349],
    [t311, t449, t439, t431],
    [t383, t373, t353, t313],
    [t431, t433, t349, t373],
    [t439, t353, t379, t443],
    [t359, t389, t347],
    [t479, t449, t313],
    [t359, t467, t331, t479],
    [t479, t353, t439, t397],
    [t313, t367, t467, t479],
    [t383, t389, t347, t487],
    [t349, t487, t401, t461],
    [t401, t443, t457, t379]]]

theorem checked2162 : wideTest 812123265686261514460290022829671411049301580734950714017371080073462810322643 18 20 39 50 matrix2162 = true := by decide +kernel

theorem core2162 : WideCore 18 20 39 :=
  wide_core (by decide) (by decide) (by decide) (by decide) height2162 checked2162


end RudinSmall.Plus.Early
