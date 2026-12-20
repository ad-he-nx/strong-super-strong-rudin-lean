module

/- Adapted from Evan Sinclair Smith, Pivot.SmallWideGroup334. The residue lists here cover inclusive window endpoints. -/

public import Rudin.Plus.Tables
public import Rudin.Plus.Sieve

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option maxRecDepth 32000
namespace RudinSmall.Plus.Early
open RudinEC RudinEC.SpanExtra RudinEC.SpanExtra.Shared

theorem signs2144 : SignData.shapeSignsWith 15 21 37 [3, 5, 7, 11, 37] = true := by decide +kernel

theorem pair2144 : SmallSat.pairCheck 15 21 37 0 = true := by decide +kernel

theorem height2144 : WideHeight 15 21 37 50 :=
  wideHeight (rounds := 0) (L := 2657) (j := 5) (by decide +kernel) signs2144 pair2144
    (by decide +kernel) (by unfold Quad.floorTest; decide +kernel) (by decide +kernel)

noncomputable def matrix2144 : List (List (List Table)) := [
  [
    [t311, t379, t317, t431],
    [t463, t433, t467, t347],
    [t353, t439, t347, t337],
    [t397, t353, t331, t347],
    [t463, t467, t349, t311],
    [t359, t443, t449, t419],
    [t463, t367, t313, t331],
    [t421, t461, t383, t449],
    [t463, t467, t421, t311],
    [t433, t367, t313, t317],
    [t421, t359, t457, t383],
    [t443, t311, t347, t373],
    [t487, t311, t401, t317],
    [t433, t457, t353, t419],
    [t401, t373, t449, t397],
    [t313, t311, t419, t449],
    [t461, t467, t367, t373],
    [t433, t443, t349, t467],
    [t367, t317, t397, t389],
    [t367, t431, t331, t347],
    [t461, t401, t479, t389],
    [t463, t317, t401, t439],
    [t373, t349, t401, t337],
    [t359, t433, t373, t443]],
  [
    [t461, t401, t457, t317],
    [t389, t443, t373, t397],
    [t463, t419, t431],
    [t337, t373, t347, t311],
    [t433, t317, t401, t331],
    [t353, t401, t379, t433],
    [t419, t331, t311, t409],
    [t479, t457, t419, t347],
    [t373, t317, t383, t409],
    [t449, t353, t389, t349],
    [t487, t401, t379, t331],
    [t449, t479, t457],
    [t383, t367, t409, t313],
    [t419, t331, t389, t379],
    [t449, t409, t313, t347],
    [t331, t439, t433, t379],
    [t421, t401, t479, t379],
    [t419, t353, t313, t421],
    [t461, t389, t397, t383],
    [t379, t487, t433, t443],
    [t331, t439, t479, t359],
    [t337, t349, t313, t443],
    [t479, t433, t443, t449],
    [t443, t337, t409, t383]]]

theorem checked2144 : wideTest 812123265686261514460290022829671411049301580734950714017371080073462810322643 15 21 37 50 matrix2144 = true := by decide +kernel

theorem core2144 : WideCore 15 21 37 :=
  wide_core (by decide) (by decide) (by decide) (by decide) height2144 checked2144


theorem signs2145 : SignData.shapeSignsWith 15 21 38 [3, 5, 7, 17, 19, 23] = true := by decide +kernel

theorem pair2145 : SmallSat.pairCheck 15 21 38 0 = true := by decide +kernel

theorem height2145 : WideHeight 15 21 38 60 :=
  wideHeight (rounds := 0) (L := 1908) (j := 5) (by decide +kernel) signs2145 pair2145
    (by decide +kernel) (by unfold Quad.floorTest; decide +kernel) (by decide +kernel)

noncomputable def matrix2145 : List (List (List Table)) := [
  [
    [t463, t313, t409, t449],
    [t487, t317, t313, t449],
    [t461, t487, t337, t359],
    [t433, t443, t421, t487],
    [t419, t379, t467, t347],
    [t337, t379, t457, t331],
    [t349, t449, t389, t331],
    [t439, t331, t367, t347],
    [t311, t389, t349, t433],
    [t463, t409, t331, t401],
    [t383, t367, t331, t373],
    [t439, t337, t313, t317],
    [t431, t313, t337, t311],
    [t331, t487, t347, t389],
    [t467, t439, t461, t337],
    [t347, t419, t487, t431],
    [t487, t353, t349, t449],
    [t487, t331, t313, t383],
    [t467, t347, t311, t317],
    [t383, t353, t331, t349],
    [t443, t383, t409, t353],
    [t397, t463, t331, t313],
    [t421, t389, t379, t331],
    [t487, t373, t349, t379],
    [t479, t397, t439, t449],
    [t389, t487, t401, t313],
    [t433, t311, t443, t467],
    [t419, t449, t457, t389],
    [t311, t373, t431, t389]],
  [
    [t383, t419, t379, t317],
    [t443, t331, t389, t409],
    [t449, t311, t389, t461],
    [t479, t383, t359, t349],
    [t373, t463, t313, t349],
    [t353, t383, t317, t457],
    [t467, t331, t311, t373],
    [t449, t479, t463, t317],
    [t419, t337, t401, t457],
    [t409, t487, t433, t397],
    [t431, t443, t337, t449],
    [t373, t379, t313, t337],
    [t409, t467, t449, t359],
    [t419, t397, t353, t337],
    [t373, t461, t397, t457],
    [t467, t367, t331, t401],
    [t467, t463, t461, t349],
    [t443, t311, t349, t379],
    [t457, t463, t487, t313],
    [t389, t433, t463, t367],
    [t431, t409, t359, t463],
    [t479, t353, t311, t379],
    [t487, t331, t367, t311],
    [t349, t431, t359, t379],
    [t419, t449, t461],
    [t359, t379, t331, t439],
    [t311, t433, t379],
    [t449, t397, t313, t337],
    [t419, t383, t463, t353]]]

theorem checked2145 : wideTest 812123265686261514460290022829671411049301580734950714017371080073462810322643 15 21 38 60 matrix2145 = true := by decide +kernel

theorem core2145 : WideCore 15 21 38 :=
  wide_core (by decide) (by decide) (by decide) (by decide) height2145 checked2145


theorem signs2146 : SignData.shapeSignsWith 16 17 35 [3, 5, 7, 17, 19] = true := by decide +kernel

theorem pair2146 : SmallSat.pairCheck 16 17 35 0 = true := by decide +kernel

theorem height2146 : WideHeight 16 17 35 57 :=
  wideHeight (rounds := 0) (L := 2112) (j := 5) (by decide +kernel) signs2146 pair2146
    (by decide +kernel) (by unfold Quad.floorTest; decide +kernel) (by decide +kernel)

noncomputable def matrix2146 : List (List (List Table)) := [
  [
    [t353, t379, t487, t331],
    [t439, t409, t367, t353],
    [t419, t313, t353, t373],
    [t457, t401, t349, t383],
    [t443, t389, t349, t337],
    [t449, t463, t421, t359],
    [t431, t347, t397, t337],
    [t431, t449, t349, t367],
    [t379, t389, t311, t353],
    [t383, t347, t349, t367],
    [t443, t479, t349, t359],
    [t409, t401, t457, t461],
    [t401, t359, t409, t317],
    [t467, t349, t337, t431],
    [t409, t487, t379, t313],
    [t479, t449, t353, t317],
    [t373, t313, t353, t331],
    [t463, t331, t317, t347],
    [t397, t487, t443, t317],
    [t449, t379, t311, t431],
    [t409, t431, t479, t367],
    [t443, t421, t479, t431],
    [t449, t461, t317, t457],
    [t409, t353, t389, t373],
    [t383, t461, t463, t347],
    [t463, t347, t419, t409],
    [t439, t367, t373, t379],
    [t443, t389, t479, t379]],
  [
    [t479, t431, t487, t347],
    [t389, t311, t443, t431],
    [t313, t353, t383, t317],
    [t461, t449, t353, t337],
    [t379, t421, t331, t349],
    [t467, t337, t479, t431],
    [t317, t353, t461, t379],
    [t379, t419, t439, t383],
    [t401, t421, t397, t311],
    [t401, t353, t463, t367],
    [t337, t359, t367, t311],
    [t421, t439, t443, t431],
    [t461, t449, t317, t431],
    [t419, t311, t349, t337],
    [t313, t383, t443, t347],
    [t337, t367, t331, t311],
    [t479, t421, t431, t347],
    [t449, t401, t317, t331],
    [t353, t317, t359, t461],
    [t331, t383, t379, t389],
    [t349, t317, t383, t347],
    [t461, t401, t347, t337],
    [t331, t443, t359, t311],
    [t367, t431, t379, t317],
    [t359, t311, t467, t431],
    [t389, t457, t359, t367],
    [t463, t401, t373, t467],
    [t379, t373, t389, t421]],
  [
    [t359, t467, t397],
    [t311, t337, t349, t317],
    [t347, t317, t479],
    [t383, t389, t443],
    [t479, t461, t463],
    [t463, t373, t409, t397],
    [t383, t359, t467],
    [t353, t431, t313],
    [t359, t311, t421],
    [t383, t433, t359, t397],
    [t353, t439, t419, t313],
    [t433, t331, t349],
    [t383, t347, t463, t457],
    [t353, t337, t313],
    [t433, t313, t421, t331],
    [t383, t431, t313],
    [t331, t409, t353, t421],
    [t431, t353, t337, t367],
    [t383, t457, t389, t373],
    [t389, t353, t317],
    [t487, t313, t433, t461],
    [t383, t367, t313, t317],
    [t313, t457, t311, t317],
    [t419, t409, t457],
    [t383, t419, t311, t347],
    [t389, t311, t337, t331],
    [t397, t313, t337, t457],
    [t479, t383, t431]]]

theorem checked2146 : wideTest 812123265686261514460290022829671411049301580734950714017371080073462810322643 16 17 35 57 matrix2146 = true := by decide +kernel

theorem core2146 : WideCore 16 17 35 :=
  wide_core (by decide) (by decide) (by decide) (by decide) height2146 checked2146


theorem signs2147 : SignData.shapeSignsWith 16 17 36 [3, 5, 17, 19] = true := by decide +kernel

theorem pair2147 : SmallSat.pairCheck 16 17 36 0 = true := by decide +kernel

theorem height2147 : WideHeight 16 17 36 50 :=
  wideHeight (rounds := 0) (L := 2642) (j := 5) (by decide +kernel) signs2147 pair2147
    (by decide +kernel) (by unfold Quad.floorTest; decide +kernel) (by decide +kernel)

noncomputable def matrix2147 : List (List (List Table)) := [
  [
    [t479, t373, t467, t313],
    [t433, t401, t373, t337],
    [t439, t449, t401, t431],
    [t467, t443, t439, t487],
    [t467, t421, t401, t313],
    [t449, t443, t487, t311],
    [t421, t463, t367, t419],
    [t433, t439, t347, t431],
    [t373, t401, t317, t383],
    [t449, t421, t317, t359],
    [t353, t313, t311, t367],
    [t311, t383, t421, t373],
    [t313, t457, t479, t337],
    [t439, t359, t331, t397],
    [t457, t379, t311, t313],
    [t487, t349, t461, t313],
    [t479, t317, t313, t383],
    [t467, t487, t313, t421],
    [t439, t449, t457, t337],
    [t353, t419, t487, t443],
    [t337, t457, t353, t373],
    [t463, t373, t467, t349],
    [t433, t383, t431, t367],
    [t467, t457, t379, t401]],
  [
    [t347, t421, t439, t479],
    [t353, t349, t421, t311],
    [t457, t409, t401, t383],
    [t487, t419, t479, t353],
    [t479, t487, t347],
    [t359, t311, t431, t337],
    [t449, t349, t317, t337],
    [t383, t401, t379, t461],
    [t359, t457, t347, t331],
    [t419, t409, t311, t317],
    [t379, t401, t443, t383],
    [t421, t359, t487, t397],
    [t449, t397, t311, t401],
    [t419, t317, t347, t313],
    [t433, t443, t463, t479],
    [t409, t373, t419, t331],
    [t467, t337, t379, t439],
    [t419, t443, t421, t337],
    [t433, t457, t461, t419],
    [t487, t359, t383, t331],
    [t467, t409, t311, t367],
    [t349, t367, t383, t317],
    [t419, t331, t317, t313],
    [t383, t373, t347, t431]],
  [
    [t467, t419, t439],
    [t431, t359, t367, t461],
    [t383, t397, t401],
    [t383, t353, t401, t397],
    [t449, t409, t313, t433],
    [t313, t337, t359, t353],
    [t401, t443, t409],
    [t467, t337, t401, t421],
    [t317, t373, t383, t313],
    [t433, t401, t313, t331],
    [t461, t367, t397, t353],
    [t353, t397, t373, t311],
    [t433, t359, t313],
    [t359, t463, t331],
    [t419, t367, t409, t463],
    [t367, t359, t439, t337],
    [t311, t317, t439],
    [t353, t311, t373],
    [t373, t353, t467],
    [t443, t383, t409],
    [t433, t421, t317, t313],
    [t401, t479, t439],
    [t353, t337, t419, t439],
    [t383, t409, t449]]]

theorem checked2147 : wideTest 812123265686261514460290022829671411049301580734950714017371080073462810322643 16 17 36 50 matrix2147 = true := by decide +kernel

theorem core2147 : WideCore 16 17 36 :=
  wide_core (by decide) (by decide) (by decide) (by decide) height2147 checked2147


theorem signs2148 : SignData.shapeSignsWith 16 17 37 [3, 5, 7, 17, 37] = true := by decide +kernel

theorem pair2148 : SmallSat.pairCheck 16 17 37 0 = true := by decide +kernel

theorem height2148 : WideHeight 16 17 37 65 :=
  wideHeight (rounds := 0) (L := 1639) (j := 5) (by decide +kernel) signs2148 pair2148
    (by decide +kernel) (by unfold Quad.floorTest; decide +kernel) (by decide +kernel)

noncomputable def matrix2148 : List (List (List Table)) := [
  [
    [t379, t311, t383, t457],
    [t449, t383, t397, t463],
    [t457, t431, t421, t401],
    [t383, t313, t389, t331],
    [t397, t487, t457, t373],
    [t461, t383, t439, t317],
    [t461, t401, t331, t353],
    [t449, t487, t313, t397],
    [t409, t379, t457, t389],
    [t337, t373, t367, t389],
    [t383, t311, t419, t461],
    [t389, t313, t401, t311],
    [t439, t389, t347, t431],
    [t431, t409, t383, t331],
    [t367, t409, t389, t373],
    [t383, t311, t421, t317],
    [t461, t353, t439, t409],
    [t439, t331, t379, t467],
    [t433, t401, t337, t311],
    [t457, t401, t367, t359],
    [t401, t373, t379, t397],
    [t439, t389, t347, t367],
    [t467, t331, t383, t443],
    [t449, t457, t337, t311],
    [t409, t421, t331, t313],
    [t397, t457, t487, t353],
    [t461, t379, t431, t367],
    [t467, t349, t347, t337],
    [t409, t313, t401, t419],
    [t439, t457, t353, t449],
    [t461, t401, t373, t313],
    [t373, t409, t313, t337]],
  [
    [t359, t379, t331, t337],
    [t431, t439, t373, t347],
    [t347, t337, t313, t433],
    [t421, t457, t419, t349],
    [t401, t359, t349, t409],
    [t313, t359, t401, t311],
    [t383, t421, t439, t331],
    [t409, t479, t353, t389],
    [t433, t449, t457, t379],
    [t431, t349, t409, t373],
    [t457, t373, t313, t409],
    [t397, t379, t401, t349],
    [t421, t317, t397, t439],
    [t401, t359, t461, t373],
    [t431, t439, t389],
    [t431, t439, t311, t401],
    [t449, t479, t409, t463],
    [t383, t337, t367, t311],
    [t397, t331, t487, t379],
    [t313, t353, t373, t331],
    [t389, t463, t457, t379],
    [t421, t359, t419, t367],
    [t313, t389, t443, t463],
    [t397, t379, t443, t311],
    [t373, t419, t397, t313],
    [t383, t353, t379, t349],
    [t383, t443, t409, t359],
    [t443, t457, t467, t347],
    [t461, t431, t359, t487],
    [t401, t421, t389, t397],
    [t443, t317, t389, t479],
    [t383, t359, t421, t373]]]

theorem checked2148 : wideTest 812123265686261514460290022829671411049301580734950714017371080073462810322643 16 17 37 65 matrix2148 = true := by decide +kernel

theorem core2148 : WideCore 16 17 37 :=
  wide_core (by decide) (by decide) (by decide) (by decide) height2148 checked2148


theorem signs2149 : SignData.shapeSignsWith 16 17 39 [3, 11, 13, 17, 23] = true := by decide +kernel

theorem pair2149 : SmallSat.pairCheck 16 17 39 0 = true := by decide +kernel

theorem height2149 : WideHeight 16 17 39 56 :=
  wideHeight (rounds := 0) (L := 2193) (j := 5) (by decide +kernel) signs2149 pair2149
    (by decide +kernel) (by unfold Quad.floorTest; decide +kernel) (by decide +kernel)

noncomputable def matrix2149 : List (List (List Table)) := [
  [
    [t449, t367, t311, t419],
    [t409, t467, t401, t313],
    [t449, t313, t401, t467],
    [t409, t443, t331, t397],
    [t419, t331, t463, t467],
    [t487, t457, t431, t401],
    [t433, t443, t379, t331],
    [t479, t337, t347, t397],
    [t419, t313, t479, t389],
    [t359, t311, t463, t383],
    [t409, t379, t397, t457],
    [t439, t367, t431, t337],
    [t439, t349, t337, t311],
    [t461, t431, t487, t421],
    [t431, t433, t397, t311],
    [t409, t463, t401, t353],
    [t421, t353, t367, t311],
    [t409, t311, t317, t487],
    [t311, t449, t349, t397],
    [t463, t421, t461, t311],
    [t311, t379, t353, t463],
    [t419, t421, t461, t389],
    [t409, t317, t337, t431],
    [t457, t349, t311, t359],
    [t409, t467, t359, t443],
    [t433, t347, t379, t349],
    [t419, t463, t487, t331]],
  [
    [t317, t433, t347, t313],
    [t457, t467, t317, t397],
    [t443, t479, t313, t433],
    [t433, t311, t487, t359],
    [t349, t467, t337, t421],
    [t379, t443, t421, t479],
    [t401, t353, t379, t383],
    [t379, t431, t401, t433],
    [t487, t313, t409, t349],
    [t349, t379, t313],
    [t467, t359, t421, t443],
    [t449, t461, t331, t349],
    [t359, t331, t317, t337],
    [t439, t467, t457, t397],
    [t349, t331, t311, t421],
    [t379, t373, t349, t479],
    [t449, t397, t389, t311],
    [t367, t431, t379, t337],
    [t419, t409, t317, t359],
    [t421, t461, t397, t313],
    [t443, t313, t421, t457],
    [t409, t401, t379, t317],
    [t349, t337, t367, t331],
    [t379, t401, t337, t409],
    [t487, t331, t367, t347],
    [t349, t421, t439, t353],
    [t367, t317, t349, t397]]]

theorem checked2149 : wideTest 812123265686261514460290022829671411049301580734950714017371080073462810322643 16 17 39 56 matrix2149 = true := by decide +kernel

theorem core2149 : WideCore 16 17 39 :=
  wide_core (by decide) (by decide) (by decide) (by decide) height2149 checked2149


theorem signs2150 : SignData.shapeSignsWith 16 18 35 [3, 5, 7, 17, 19] = true := by decide +kernel

theorem pair2150 : SmallSat.pairCheck 16 18 35 0 = true := by decide +kernel

theorem height2150 : WideHeight 16 18 35 51 :=
  wideHeight (rounds := 0) (L := 2624) (j := 5) (by decide +kernel) signs2150 pair2150
    (by decide +kernel) (by unfold Quad.floorTest; decide +kernel) (by decide +kernel)

noncomputable def matrix2150 : List (List (List Table)) := [
  [
    [t401, t337, t347, t331],
    [t443, t337, t317, t467],
    [t421, t313, t439, t379],
    [t389, t401, t467, t313],
    [t461, t467, t349, t367],
    [t419, t317, t467, t433],
    [t439, t349, t317, t401],
    [t443, t347, t421, t401],
    [t487, t311, t449, t359],
    [t409, t419, t479, t431],
    [t439, t313, t401, t419],
    [t439, t383, t433, t419],
    [t439, t317, t373, t409],
    [t439, t353, t431, t457],
    [t479, t409, t311, t461],
    [t401, t311, t463, t337],
    [t449, t439, t389, t373],
    [t439, t397, t419, t457],
    [t311, t479, t337, t379],
    [t467, t359, t331, t409],
    [t479, t439, t383, t409],
    [t359, t401, t337, t463],
    [t311, t389, t331, t317],
    [t383, t479, t373, t347],
    [t449, t409, t353, t461]],
  [
    [t419, t379, t443, t311],
    [t479, t313, t311, t421],
    [t419, t439, t457, t317],
    [t397, t401, t373, t431],
    [t479, t313, t401, t337],
    [t367, t467, t389, t353],
    [t353, t347, t311, t359],
    [t467, t317, t347, t359],
    [t367, t373, t311, t353],
    [t367, t421, t389, t383],
    [t479, t467, t311, t463],
    [t311, t331, t349, t389],
    [t367, t449, t347, t457],
    [t379, t433, t487, t397],
    [t359, t383, t337, t421],
    [t443, t487, t397, t383],
    [t419, t379, t373, t389],
    [t461, t457, t443],
    [t389, t353, t401, t419],
    [t439, t331, t443, t431],
    [t367, t479, t313, t337],
    [t419, t373, t367, t359],
    [t419, t349, t467, t457],
    [t479, t331, t461, t347],
    [t421, t461, t479, t383]],
  [
    [t443, t439, t379],
    [t431, t389, t419, t421],
    [t401, t389, t467, t421],
    [t353, t449, t359, t373],
    [t397, t347, t421],
    [t431, t487, t349],
    [t389, t331, t449, t311],
    [t347, t359, t439],
    [t431, t461, t449],
    [t397, t421, t443, t317],
    [t467, t359, t349],
    [t487, t313, t337, t359],
    [t439, t331, t457, t461],
    [t397, t349, t367],
    [t421, t401, t419, t461],
    [t479, t397, t349, t311],
    [t443, t463, t401],
    [t353, t383, t359, t431],
    [t311, t389, t331, t337],
    [t359, t331, t337, t373],
    [t349, t487, t373],
    [t373, t419, t359],
    [t311, t409, t347],
    [t383, t439, t433, t457],
    [t431, t457, t373, t337]]]

theorem checked2150 : wideTest 812123265686261514460290022829671411049301580734950714017371080073462810322643 16 18 35 51 matrix2150 = true := by decide +kernel

theorem core2150 : WideCore 16 18 35 :=
  wide_core (by decide) (by decide) (by decide) (by decide) height2150 checked2150


theorem signs2151 : SignData.shapeSignsWith 16 18 37 [3, 7, 19, 37] = true := by decide +kernel

theorem pair2151 : SmallSat.pairCheck 16 18 37 0 = true := by decide +kernel

theorem height2151 : WideHeight 16 18 37 57 :=
  wideHeight (rounds := 0) (L := 2123) (j := 5) (by decide +kernel) signs2151 pair2151
    (by decide +kernel) (by unfold Quad.floorTest; decide +kernel) (by decide +kernel)

noncomputable def matrix2151 : List (List (List Table)) := [
  [
    [t379, t331, t421, t359],
    [t461, t359, t449, t347],
    [t467, t487, t479, t421],
    [t389, t353, t409, t337],
    [t379, t433, t311, t367],
    [t433, t401, t479, t311],
    [t487, t431, t397, t347],
    [t337, t353, t421, t419],
    [t479, t449, t311, t397],
    [t401, t389, t431, t461],
    [t373, t479, t317, t367],
    [t439, t431, t337, t311],
    [t401, t409, t347, t313],
    [t421, t487, t431, t353],
    [t409, t311, t337, t487],
    [t419, t479, t389, t367],
    [t431, t419, t383, t337],
    [t367, t349, t431, t317],
    [t463, t467, t367, t401],
    [t367, t379, t487, t409],
    [t463, t347, t397, t487],
    [t331, t433, t439, t397],
    [t431, t463, t419, t359],
    [t367, t331, t431, t317],
    [t439, t317, t397, t337],
    [t439, t353, t313, t383],
    [t479, t409, t487, t373],
    [t419, t373, t463, t359]],
  [
    [t419, t421, t331, t379],
    [t337, t331, t359, t317],
    [t353, t461, t431, t467],
    [t379, t353, t397, t389],
    [t383, t463, t421, t353],
    [t443, t439, t389, t479],
    [t439, t389, t349, t347],
    [t373, t349, t383, t367],
    [t467, t313, t433, t443],
    [t419, t409, t313, t467],
    [t401, t331, t461, t383],
    [t337, t331, t367, t317],
    [t383, t487, t373, t347],
    [t461, t373, t389, t433],
    [t353, t439, t349, t311],
    [t467, t317, t397, t419],
    [t389, t359, t461, t397],
    [t397, t419, t349, t401],
    [t419, t367, t487, t331],
    [t421, t347, t397, t449],
    [t389, t433, t379, t337],
    [t439, t433, t367, t311],
    [t379, t367, t433],
    [t379, t449, t409, t421],
    [t443, t337, t347, t313],
    [t433, t431, t373, t397],
    [t389, t479, t467],
    [t317, t463, t373, t397]]]

theorem checked2151 : wideTest 812123265686261514460290022829671411049301580734950714017371080073462810322643 16 18 37 57 matrix2151 = true := by decide +kernel

theorem core2151 : WideCore 16 18 37 :=
  wide_core (by decide) (by decide) (by decide) (by decide) height2151 checked2151


end RudinSmall.Plus.Early
