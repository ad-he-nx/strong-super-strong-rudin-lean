/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.SpanResult
public import Rudin.SpanPacked

@[expose] public section


/-!
Certificate replay can be split into separate arithmetic and search
jobs. The equations for each job are public in the statement. A table
is useful only after enough entries have been verified to exclude
every branch in the appropriate search.
-/
namespace Rudin.Span
open RudinABC

theorem packed13 (t : Certificates) (ok : Wheel.replay t 13 = true) :
    Strong ∧ SuperStrong ∧ AllScales :=
  let h := Wheel.verified t (by decide) initial13 ok
  ⟨strong_of_span h,super_of_span h,allScales_of_span h⟩

theorem split13 (small wide : Table) (A B : Masks)
    (arith1 : ∀ x y, Wheel.compile earlyRange (lookup small) x y = A x y)
    (arith2 : ∀ x y, Wheel.compile middleRange (lookup wide) x y = B x y)
    (visit1 : Search.early 13 A = true) (visit2 : Search.middle B = true) :
    Strong ∧ SuperStrong ∧ AllScales := by
  apply packed13 ⟨small,wide⟩
  simp only [Wheel.replay,funext (fun x => funext (arith1 x)),
    funext (fun x => funext (arith2 x)),visit1,visit2,Bool.and_true]

/-- At each jump the only possible open comparison is an actual tie
or improvement by a primitive progression from the unchecked range. -/
theorem jump_interval {N : ℕ} (hj : Jump N) (lo : 58 < N) (hi : N < 18096) :
    71 ≤ N ∧ N ≤ 17877 := by
  obtain ⟨i,rfl⟩ := (jump_iff N).mp hj
  have h₁ : 12 < i := pos_strict.lt_iff_lt.mp (by rw [show pos 12=57 by decide]; omega)
  have h₂ : i < 219 := pos_strict.lt_iff_lt.mp (by rw [show pos 219=18095 by decide]; omega)
  have l := pos_strict.monotone (by omega : 13 ≤ i)
  have u := pos_strict.monotone (by omega : i ≤ 218)
  rw [show pos 13=70 by decide] at l
  rw [show pos 218=17876 by decide] at u
  omega

end Rudin.Span
