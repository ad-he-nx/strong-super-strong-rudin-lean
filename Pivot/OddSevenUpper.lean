module

public import Pivot.OddSevenSelect
public import Pivot.WindowAverage

@[expose] public section

/-!
Apply the averaged PS3 estimate to the selected sublist. The two scalar
envelopes are the existing WindowAverage bounds. Only the upper estimate
is proved here, under the explicit PS3 hypothesis.
-/
set_option autoImplicit false
noncomputable section
open RudinsConjecture RudinWindow RudinPivotTransfer

namespace RudinOddSeven

theorem odd_marks_upper (upper : PS3) {K q a : ℕ} (good : IsNontrivial q a)
    (odd : Odd q) (many : 220 ≤ K) (few : K ≤ 1999)
    (n : Fin K → ℕ) (mono : StrictMono n) (thin : ∀ i, 8*n i < 3*K^2)
    (hits : ∀ i, IsSquare (q*n i+a)) :
    Real.log (4*(q:ℝ)) < 2195 + 2*((K:ℝ)-220) := by
  obtain ⟨z,b,lo,size,pos,co,m,ordered,width,roots⟩ :=
    odd_packet good odd many few n mono thin hits
  have h := upper z (8*q) b lo (size.trans few) (Nat.mul_pos (by decide) good.1)
    pos co m ordered width roots
  rw [Nat.cast_mul,Nat.cast_ofNat] at h
  have qpos : 0 < (q:ℝ) := Nat.cast_pos.mpr good.1
  have cmp : Real.log (4*(q:ℝ)) ≤ Real.log (8*(q:ℝ)) :=
    Real.log_le_log (by positivity) (by linarith only [qpos])
  rcases le_total z 220 with l | r
  · have high : (220:ℝ) ≤ K := by exact_mod_cast many
    linarith only [cmp,h,RudinWindow.before lo l,high]
  · have le : (z:ℝ) ≤ K := by exact_mod_cast size
    linarith only [cmp,h,RudinWindow.after r,le]

/-- The hypotheses permit odd q = 3. No strict comparison at step 8q
and no assumption on smaller lengths enter this upper estimate. -/
theorem odd_upper (upper : PS3) {K N q a : ℕ} (good : IsNontrivial q a)
    (odd : Odd q) (score : Q N q a = K) (many : 220 ≤ K) (few : K ≤ 1999)
    (width : 8*N < 3*K^2) :
    Real.log (4*(q:ℝ)) < 2195 + 2*((K:ℝ)-220) := by
  obtain ⟨n,mono,marks⟩ := positions score
  have thin (i : Fin K) : 8*n i < 3*K^2 :=
    (Nat.mul_le_mul_left 8 (marks i).1.le).trans_lt width
  exact odd_marks_upper upper good odd many few n mono thin (fun i => (marks i).2)

end RudinOddSeven
