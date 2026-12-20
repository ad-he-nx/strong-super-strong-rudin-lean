module

/- Adapted from Evan Sinclair Smith, Pivot.SmallWideGroup287. The residue lists here cover inclusive window endpoints. -/

public import Rudin.Plus.Tables
public import Rudin.Plus.Sieve

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option maxRecDepth 32000
namespace RudinSmall.Plus.Early
open RudinEC RudinEC.SpanExtra RudinEC.SpanExtra.Shared

theorem signs1769 : SignData.shapeSignsWith 8 25 36 [3, 5, 7, 11, 17] = true := by decide +kernel

theorem pair1769 : SmallSat.pairCheck 8 25 36 0 = true := by decide +kernel

theorem height1769 : WideHeight 8 25 36 51 :=
  wideHeight (rounds := 0) (L := 2544) (j := 5) (by decide +kernel) signs1769 pair1769
    (by decide +kernel) (by unfold Quad.floorTest; decide +kernel) (by decide +kernel)

noncomputable def matrix1769 : List (List (List Table)) := [
  [
    [t467, t313, t463, t457],
    [t337, t433, t311, t463],
    [t359, t313, t311, t461],
    [t449, t347, t389, t397],
    [t383, t449, t353, t367],
    [t379, t317, t409, t433],
    [t419, t443, t409, t349],
    [t317, t353, t433, t379],
    [t463, t353, t409, t359],
    [t467, t433, t383, t373],
    [t443, t461, t353, t379],
    [t463, t349, t313, t347],
    [t461, t467, t337, t449],
    [t449, t439, t367, t431],
    [t463, t467, t311, t433],
    [t467, t317, t449, t347],
    [t383, t401, t389, t479],
    [t409, t317, t349, t373],
    [t359, t409, t479, t439],
    [t337, t463, t373, t379],
    [t467, t461, t313, t443],
    [t479, t367, t409, t389],
    [t449, t431, t331, t313],
    [t449, t409, t331, t467],
    [t383, t467, t373, t313]],
  [
    [t449, t487, t401, t313],
    [t367, t317, t331, t467],
    [t419, t331, t311, t367],
    [t379, t317, t373, t457],
    [t349, t421, t373, t409],
    [t431, t457, t421, t353],
    [t463, t439, t359, t353],
    [t359, t401, t347, t383],
    [t349, t353, t431, t313],
    [t389, t337, t439, t433],
    [t419, t359, t487, t433],
    [t359, t313, t383, t419],
    [t397, t373, t433, t337],
    [t479, t379, t383, t409],
    [t461, t353, t479, t331],
    [t353, t409, t463, t349],
    [t449, t311, t379],
    [t373, t359, t389, t347],
    [t431, t311, t433, t379],
    [t419, t409, t317, t367],
    [t359, t433, t383, t347],
    [t457, t379, t487, t349],
    [t467, t463, t397, t313],
    [t467, t409, t449, t313],
    [t379, t337, t373, t389]],
  [
    [t397, t479, t461, t419],
    [t449, t397, t431],
    [t331, t311, t349, t383],
    [t353, t419, t479, t311],
    [t373, t467, t409],
    [t401, t463, t389, t359],
    [t449, t379, t463],
    [t317, t389, t331, t367],
    [t311, t433, t337],
    [t353, t317, t409, t397],
    [t449, t373, t409, t349],
    [t457, t487, t311, t401],
    [t317, t349, t463],
    [t373, t457, t349],
    [t467, t439, t431, t433],
    [t449, t367, t409],
    [t461, t337, t367],
    [t379, t311, t487, t383],
    [t401, t439, t349],
    [t331, t479, t353],
    [t449, t409, t373, t461],
    [t347, t373, t431, t457],
    [t409, t431, t337],
    [t313, t337, t367, t431],
    [t397, t331, t313, t353]]]

theorem checked1769 : wideTest 812123265686261514460290022829671411049301580734950714017371080073462810322643 8 25 36 51 matrix1769 = true := by decide +kernel

theorem core1769 : WideCore 8 25 36 :=
  wide_core (by decide) (by decide) (by decide) (by decide) height1769 checked1769


theorem signs1770 : SignData.shapeSignsWith 8 25 38 [3, 5, 13, 17, 19] = true := by decide +kernel

theorem pair1770 : SmallSat.pairCheck 8 25 38 0 = true := by decide +kernel

theorem height1770 : WideHeight 8 25 38 61 :=
  wideHeight (rounds := 0) (L := 1812) (j := 5) (by decide +kernel) signs1770 pair1770
    (by decide +kernel) (by unfold Quad.floorTest; decide +kernel) (by decide +kernel)

noncomputable def matrix1770 : List (List (List Table)) := [
  [
    [t409, t347, t449, t431],
    [t349, t353, t401, t389],
    [t359, t353, t311, t367],
    [t409, t431, t311, t359],
    [t397, t449, t487, t439],
    [t421, t317, t419, t353],
    [t487, t449, t383, t419],
    [t461, t443, t467, t349],
    [t487, t467, t367, t421],
    [t439, t359, t389, t347],
    [t479, t383, t349, t347],
    [t443, t461, t313, t349],
    [t479, t359, t311, t317],
    [t461, t311, t487, t313],
    [t461, t331, t449, t419],
    [t421, t439, t449, t349],
    [t409, t389, t479, t419],
    [t419, t313, t373, t337],
    [t409, t433, t311, t347],
    [t409, t487, t373, t337],
    [t379, t311, t353, t431],
    [t463, t349, t379, t347],
    [t401, t373, t457, t317],
    [t487, t347, t419, t313],
    [t401, t383, t347, t353],
    [t487, t439, t337, t367],
    [t433, t449, t349, t409],
    [t359, t379, t313, t317],
    [t347, t487, t373, t431],
    [t389, t449, t397, t433]],
  [
    [t359, t331, t379, t397],
    [t347, t433, t373, t353],
    [t397, t409, t389, t367],
    [t317, t373, t359, t379],
    [t317, t379, t383, t359],
    [t379, t467, t389, t431],
    [t449, t313, t461, t409],
    [t313, t419, t359, t463],
    [t449, t463, t397, t317],
    [t367, t389, t313, t311],
    [t409, t487, t401, t419],
    [t419, t463, t461, t313],
    [t379, t389, t449, t457],
    [t449, t419, t487, t397],
    [t479, t401, t311, t337],
    [t479, t433, t347, t311],
    [t401, t313, t443, t419],
    [t461, t379, t349, t479],
    [t317, t449, t353, t347],
    [t401, t347, t467, t479],
    [t433, t487, t313, t347],
    [t389, t359, t313, t347],
    [t359, t421, t433, t353],
    [t313, t397, t463, t379],
    [t433, t463, t331, t461],
    [t463, t443, t433, t373],
    [t461, t431, t379, t311],
    [t431, t347, t331, t317],
    [t317, t337, t443, t419],
    [t431, t421, t409, t331]]]

theorem checked1770 : wideTest 812123265686261514460290022829671411049301580734950714017371080073462810322643 8 25 38 61 matrix1770 = true := by decide +kernel

theorem core1770 : WideCore 8 25 38 :=
  wide_core (by decide) (by decide) (by decide) (by decide) height1770 checked1770


theorem signs1771 : SignData.shapeSignsWith 8 25 39 [3, 5, 7, 13, 17, 31] = true := by decide +kernel

theorem pair1771 : SmallSat.pairCheck 8 25 39 0 = true := by decide +kernel

theorem height1771 : WideHeight 8 25 39 57 :=
  wideHeight (rounds := 0) (L := 2113) (j := 5) (by decide +kernel) signs1771 pair1771
    (by decide +kernel) (by unfold Quad.floorTest; decide +kernel) (by decide +kernel)

noncomputable def matrix1771 : List (List (List Table)) := [
  [
    [t467, t479, t313, t359],
    [t383, t347, t311, t379],
    [t409, t431, t331, t367],
    [t457, t359, t373, t461],
    [t379, t401, t443, t449],
    [t487, t317, t457, t433],
    [t337, t467, t349, t367],
    [t443, t383, t487, t331],
    [t467, t373, t389, t347],
    [t439, t373, t457, t311],
    [t461, t349, t373, t397],
    [t461, t331, t487, t431],
    [t479, t431, t379, t409],
    [t457, t439, t431, t421],
    [t467, t443, t367, t449],
    [t449, t331, t457, t317],
    [t331, t457, t463, t433],
    [t479, t389, t317, t347],
    [t337, t349, t401, t449],
    [t367, t421, t331, t443],
    [t379, t431, t449, t463],
    [t433, t457, t337, t359],
    [t479, t439, t433, t313],
    [t461, t457, t313, t349],
    [t461, t317, t373, t479],
    [t379, t457, t311, t421],
    [t331, t419, t389, t367],
    [t439, t349, t421, t313]],
  [
    [t367, t373, t397, t317],
    [t479, t311, t317, t443],
    [t463, t389, t479, t383],
    [t347, t443, t373, t479],
    [t389, t311, t431, t419],
    [t311, t401, t313, t347],
    [t487, t347, t467, t311],
    [t367, t389, t353, t347],
    [t373, t449, t401, t347],
    [t383, t317, t443, t431],
    [t433, t373, t367, t317],
    [t349, t311, t347, t367],
    [t443, t317, t433, t331],
    [t449, t337, t397, t317],
    [t449, t463, t367, t431],
    [t431, t349, t367, t373],
    [t443, t367, t461, t389],
    [t461, t347, t421, t397],
    [t389, t461, t379, t373],
    [t347, t463, t439, t317],
    [t457, t317, t373, t313],
    [t467, t457, t409, t313],
    [t487, t337, t331, t311],
    [t479, t373, t467, t463],
    [t463, t397, t431, t359],
    [t449, t337, t367, t409],
    [t463, t467, t461, t311],
    [t479, t443, t373, t457]]]

theorem checked1771 : wideTest 812123265686261514460290022829671411049301580734950714017371080073462810322643 8 25 39 57 matrix1771 = true := by decide +kernel

theorem core1771 : WideCore 8 25 39 :=
  wide_core (by decide) (by decide) (by decide) (by decide) height1771 checked1771


theorem signs1772 : SignData.shapeSignsWith 8 26 39 [3, 13, 31] = true := by decide +kernel

theorem pair1772 : SmallSat.pairCheck 8 26 39 0 = true := by decide +kernel

theorem height1772 : WideHeight 8 26 39 57 :=
  wideHeight (rounds := 0) (L := 2075) (j := 5) (by decide +kernel) signs1772 pair1772
    (by decide +kernel) (by unfold Quad.floorTest; decide +kernel) (by decide +kernel)

noncomputable def matrix1772 : List (List (List Table)) := [
  [
    [t337, t431, t353, t397],
    [t331, t439, t317, t457],
    [t487, t313, t449, t379],
    [t461, t457, t397, t331],
    [t397, t347, t313, t317],
    [t373, t367, t421, t389],
    [t383, t313, t419, t433],
    [t487, t461, t317, t379],
    [t433, t317, t331, t337],
    [t347, t367, t317, t401],
    [t367, t419, t397, t331],
    [t313, t419, t461, t347],
    [t439, t401, t487, t353],
    [t313, t449, t461, t359],
    [t353, t461, t449, t311],
    [t479, t337, t349, t353],
    [t433, t419, t461, t467],
    [t383, t347, t409, t367],
    [t337, t389, t421, t317],
    [t359, t313, t349, t401],
    [t313, t449, t383, t419],
    [t331, t373, t421, t409],
    [t337, t419, t409, t367],
    [t359, t433, t331, t373],
    [t347, t367, t313, t331],
    [t353, t421, t373, t311],
    [t367, t409, t349, t353],
    [t359, t311, t317, t349]],
  [
    [t479, t353, t449, t383],
    [t311, t397, t409, t439],
    [t421, t317, t313, t349],
    [t359, t449, t353, t439],
    [t421, t433, t431, t389],
    [t457, t443, t313, t359],
    [t449, t419, t313, t349],
    [t353, t331, t359, t373],
    [t337, t359, t431, t409],
    [t311, t359, t373, t317],
    [t443, t479, t367, t353],
    [t383, t331, t401, t389],
    [t397, t367, t461, t383],
    [t439, t331, t347, t349],
    [t431, t367, t421, t383],
    [t449, t349, t401, t347],
    [t431, t317, t311, t337],
    [t367, t359, t443],
    [t431, t359, t383, t349],
    [t457, t383, t353, t347],
    [t487, t349, t431, t359],
    [t487, t419, t439, t467],
    [t443, t347, t461, t373],
    [t461, t409, t379, t311],
    [t479, t397, t337, t409],
    [t487, t317, t349, t311],
    [t311, t479, t389, t383],
    [t449, t433, t313, t461]]]

theorem checked1772 : wideTest 812123265686261514460290022829671411049301580734950714017371080073462810322643 8 26 39 57 matrix1772 = true := by decide +kernel

theorem core1772 : WideCore 8 26 39 :=
  wide_core (by decide) (by decide) (by decide) (by decide) height1772 checked1772


theorem signs1773 : SignData.shapeSignsWith 8 27 37 [3, 5, 19, 29, 37] = true := by decide +kernel

theorem pair1773 : SmallSat.pairCheck 8 27 37 0 = true := by decide +kernel

theorem height1773 : WideHeight 8 27 37 58 :=
  wideHeight (rounds := 0) (L := 2039) (j := 5) (by decide +kernel) signs1773 pair1773
    (by decide +kernel) (by unfold Quad.floorTest; decide +kernel) (by decide +kernel)

noncomputable def matrix1773 : List (List (List Table)) := [
  [
    [t419, t353, t373, t479],
    [t463, t421, t311, t401],
    [t373, t421, t433, t457],
    [t401, t433, t443, t419],
    [t463, t439, t409, t373],
    [t479, t463, t383, t379],
    [t421, t367, t389, t353],
    [t467, t397, t347, t379],
    [t443, t421, t337, t431],
    [t439, t389, t431, t337],
    [t421, t463, t349, t467],
    [t463, t439, t347, t331],
    [t479, t401, t431, t359],
    [t479, t383, t379, t401],
    [t421, t331, t389, t367],
    [t457, t419, t311, t331],
    [t401, t433, t467, t367],
    [t431, t353, t467, t409],
    [t433, t349, t389, t379],
    [t373, t401, t367, t463],
    [t431, t347, t337, t383],
    [t421, t349, t311, t337],
    [t467, t349, t353, t419],
    [t317, t353, t409, t401],
    [t463, t347, t409, t479],
    [t479, t337, t379, t311],
    [t487, t419, t443, t421],
    [t421, t349, t433, t353]],
  [
    [t373, t379, t479, t401],
    [t331, t383, t431, t379],
    [t337, t331, t367, t353],
    [t479, t337, t353, t317],
    [t397, t313, t443, t337],
    [t311, t479, t383, t347],
    [t457, t401, t317, t337],
    [t443, t463, t317, t487],
    [t383, t337, t367, t311],
    [t373, t353, t331, t311],
    [t349, t463, t419, t443],
    [t487, t461, t349, t347],
    [t397, t349, t359, t439],
    [t401, t331, t397, t431],
    [t463, t367, t337, t373],
    [t443, t379, t347, t439],
    [t389, t337, t487, t479],
    [t311, t347, t401, t383],
    [t419, t433, t311, t349],
    [t379, t353, t331, t419],
    [t383, t421, t389, t317],
    [t439, t463, t311, t383],
    [t373, t421, t313, t409],
    [t409, t479, t433, t373],
    [t439, t443, t379, t383],
    [t467, t383, t409, t397],
    [t373, t463, t379, t383],
    [t433, t331, t337, t379]]]

theorem checked1773 : wideTest 812123265686261514460290022829671411049301580734950714017371080073462810322643 8 27 37 58 matrix1773 = true := by decide +kernel

theorem core1773 : WideCore 8 27 37 :=
  wide_core (by decide) (by decide) (by decide) (by decide) height1773 checked1773


theorem signs1774 : SignData.shapeSignsWith 8 27 38 [3, 5, 11, 19] = true := by decide +kernel

theorem pair1774 : SmallSat.pairCheck 8 27 38 1 = true := by decide +kernel

theorem height1774 : WideHeight 8 27 38 90 :=
  wideHeight (rounds := 1) (L := 875) (j := 5) (by decide +kernel) signs1774 pair1774
    (by decide +kernel) (by unfold Quad.floorTest; decide +kernel) (by decide +kernel)

noncomputable def matrix1774 : List (List (List Table)) := [
  [
    [t389, t317, t349, t431, t359, t311],
    [t383, t317, t379, t421],
    [t373, t337, t379, t467],
    [t443, t389, t313, t401],
    [t401, t397, t359, t421],
    [t397, t439, t349, t353],
    [t313, t367, t359, t317],
    [t443, t317, t449, t389],
    [t421, t419, t353, t439],
    [t401, t379, t443, t449],
    [t449, t349, t409, t313],
    [t379, t433, t337, t317],
    [t397, t373, t347, t317],
    [t359, t313, t397, t439],
    [t461, t311, t359, t433],
    [t421, t409, t431, t359],
    [t397, t457, t313, t311],
    [t457, t367, t463, t349],
    [t337, t383, t457, t449],
    [t337, t389, t487, t461],
    [t401, t383, t373, t311],
    [t449, t431, t409, t337],
    [t421, t337, t349, t431],
    [t461, t443, t337, t449],
    [t443, t463, t431, t457],
    [t461, t383, t401, t317],
    [t421, t419, t313, t397],
    [t397, t311, t337, t389],
    [t433, t379, t359, t397],
    [t461, t353, t467, t373],
    [t443, t373, t383, t379],
    [t467, t409, t419, t389],
    [t449, t359, t311, t313],
    [t457, t383, t419, t373],
    [t449, t397, t401, t317],
    [t379, t409, t433, t313],
    [t337, t401, t379, t317],
    [t433, t347, t397, t359],
    [t461, t349, t313, t419],
    [t443, t389, t373, t331],
    [t337, t433, t373, t449],
    [t463, t389, t457, t373],
    [t359, t463, t367, t443],
    [t461, t359, t487, t331]],
  [
    [t311, t379, t443, t383, t359],
    [t397, t419, t433, t461],
    [t311, t409, t313, t457],
    [t461, t367, t379, t317],
    [t461, t379, t421, t419],
    [t317, t401, t331, t379],
    [t337, t331, t373, t397],
    [t373, t349, t317, t311],
    [t421, t461, t317, t331],
    [t439, t431, t367, t313],
    [t379, t401, t317, t409],
    [t373, t419, t337, t421],
    [t379, t433, t467, t313],
    [t449, t421, t457, t409],
    [t349, t397, t331, t487],
    [t463, t331, t397, t443],
    [t389, t331, t337, t311],
    [t383, t337, t461, t373],
    [t373, t463, t337, t421],
    [t379, t359, t383, t443],
    [t359, t439, t373, t367],
    [t347, t409, t383, t433],
    [t379, t457, t433, t443],
    [t443, t409, t373, t313],
    [t379, t389, t401, t439],
    [t397, t337, t479, t383],
    [t457, t439, t461, t379],
    [t379, t431, t347, t373],
    [t383, t443, t359, t419],
    [t419, t311, t461, t409],
    [t463, t349, t337, t313],
    [t461, t463, t397, t389],
    [t349, t313, t419, t347],
    [t449, t419, t331, t397],
    [t379, t367, t373, t401],
    [t467, t359, t439, t317],
    [t461, t347, t379, t359],
    [t313, t397, t443, t317],
    [t463, t421, t373, t313],
    [t433, t443, t311, t359],
    [t317, t409, t379, t389],
    [t467, t443, t439, t347],
    [t317, t313, t389, t479],
    [t467, t379, t389, t349]]]

theorem checked1774 : wideTest 812123265686261514460290022829671411049301580734950714017371080073462810322643 8 27 38 90 matrix1774 = true := by decide +kernel

theorem core1774 : WideCore 8 27 38 :=
  wide_core (by decide) (by decide) (by decide) (by decide) height1774 checked1774


theorem signs1775 : SignData.shapeSignsWith 8 28 37 [3, 5, 7, 29, 37] = true := by decide +kernel

theorem pair1775 : SmallSat.pairCheck 8 28 37 0 = true := by decide +kernel

theorem height1775 : WideHeight 8 28 37 52 :=
  wideHeight (rounds := 0) (L := 2538) (j := 5) (by decide +kernel) signs1775 pair1775
    (by decide +kernel) (by unfold Quad.floorTest; decide +kernel) (by decide +kernel)

noncomputable def matrix1775 : List (List (List Table)) := [
  [
    [t467, t379, t431, t313],
    [t311, t337, t347, t419],
    [t367, t401, t467, t373],
    [t389, t431, t439, t401],
    [t467, t439, t347, t311],
    [t461, t479, t317, t419],
    [t487, t311, t457, t337],
    [t467, t367, t439, t419],
    [t461, t353, t431, t401],
    [t383, t389, t467, t359],
    [t431, t367, t353, t317],
    [t419, t457, t317, t373],
    [t479, t449, t409, t431],
    [t311, t449, t331, t349],
    [t383, t347, t457, t421],
    [t487, t439, t443, t389],
    [t461, t443, t349, t401],
    [t379, t467, t409, t353],
    [t311, t419, t359, t313],
    [t353, t373, t419, t317],
    [t487, t347, t419, t449],
    [t409, t313, t401, t389],
    [t397, t449, t373, t353],
    [t431, t313, t383, t419],
    [t433, t409, t419, t443]],
  [
    [t461, t317, t331, t389],
    [t383, t409, t389, t379],
    [t479, t349, t443, t421],
    [t397, t457, t433, t383],
    [t373, t487, t317, t359],
    [t449, t389, t431, t373],
    [t421, t449, t443, t347],
    [t389, t353, t449, t409],
    [t401, t479, t331, t439],
    [t389, t397, t401, t487],
    [t311, t353, t431, t337],
    [t449, t389, t397, t409],
    [t461, t317, t311, t433],
    [t317, t463, t367, t347],
    [t449, t353, t419, t311],
    [t401, t313, t367, t337],
    [t367, t397, t409, t449],
    [t313, t421, t401, t317],
    [t487, t373, t457, t313],
    [t463, t347, t337, t317],
    [t367, t401, t439, t461],
    [t401, t313, t439, t367],
    [t373, t467, t349, t461],
    [t449, t367, t373, t461],
    [t367, t487, t311, t353]]]

theorem checked1775 : wideTest 812123265686261514460290022829671411049301580734950714017371080073462810322643 8 28 37 52 matrix1775 = true := by decide +kernel

theorem core1775 : WideCore 8 28 37 :=
  wide_core (by decide) (by decide) (by decide) (by decide) height1775 checked1775


theorem signs1776 : SignData.shapeSignsWith 8 29 39 [3, 5, 7, 13, 29, 31] = true := by decide +kernel

theorem pair1776 : SmallSat.pairCheck 8 29 39 0 = true := by decide +kernel

theorem height1776 : WideHeight 8 29 39 64 :=
  wideHeight (rounds := 0) (L := 1659) (j := 5) (by decide +kernel) signs1776 pair1776
    (by decide +kernel) (by unfold Quad.floorTest; decide +kernel) (by decide +kernel)

noncomputable def matrix1776 : List (List (List Table)) := [
  [
    [t359, t421, t383, t337, t431],
    [t337, t383, t439, t373],
    [t457, t397, t349, t359],
    [t479, t457, t389, t421],
    [t439, t389, t379, t461],
    [t439, t311, t463, t359],
    [t449, t389, t467, t379],
    [t311, t367, t389, t449],
    [t331, t487, t449, t317],
    [t461, t349, t311, t463],
    [t431, t331, t353, t337],
    [t463, t443, t373, t347],
    [t439, t367, t433, t431],
    [t431, t347, t349, t433],
    [t433, t401, t487, t337],
    [t359, t479, t313, t347],
    [t467, t383, t349, t449],
    [t337, t389, t419, t311],
    [t431, t409, t331, t349],
    [t313, t419, t347, t461],
    [t461, t487, t419, t337],
    [t431, t397, t389, t337],
    [t463, t359, t349, t347],
    [t487, t389, t457, t317],
    [t431, t457, t463, t311],
    [t359, t311, t373, t347],
    [t463, t397, t431, t419],
    [t479, t359, t347, t311],
    [t389, t379, t337, t353],
    [t467, t439, t421, t431],
    [t449, t359, t487, t389]],
  [
    [t433, t353, t383, t337],
    [t347, t439, t317, t373],
    [t313, t461, t347, t433],
    [t457, t331, t419, t449],
    [t443, t331, t421, t467],
    [t479, t431, t433, t367],
    [t461, t401, t331, t349],
    [t373, t479, t367, t331],
    [t431, t449, t367, t313],
    [t463, t439, t331, t409],
    [t347, t389, t449, t337],
    [t461, t367, t379, t317],
    [t479, t349, t461, t463],
    [t379, t467, t353, t479],
    [t347, t389, t397, t313],
    [t487, t463, t461, t317],
    [t487, t359, t409, t401],
    [t431, t349, t373, t439],
    [t449, t401, t397],
    [t479, t461, t331, t367],
    [t449, t347, t331, t443],
    [t467, t347, t383, t337],
    [t419, t331, t353, t359],
    [t461, t367, t443, t401],
    [t383, t373, t313, t421],
    [t383, t373, t433, t353],
    [t479, t443, t347, t349],
    [t433, t367, t421, t443],
    [t409, t331, t389, t461],
    [t313, t419, t443, t373],
    [t463, t311, t479, t389]]]

theorem checked1776 : wideTest 812123265686261514460290022829671411049301580734950714017371080073462810322643 8 29 39 64 matrix1776 = true := by decide +kernel

theorem core1776 : WideCore 8 29 39 :=
  wide_core (by decide) (by decide) (by decide) (by decide) height1776 checked1776


end RudinSmall.Plus.Early
