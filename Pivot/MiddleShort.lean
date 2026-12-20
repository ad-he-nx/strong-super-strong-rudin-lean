module

public import Pivot.MiddleTable
public import Pivot.MiddleCap
public import Pivot.MiddleSparse

@[expose] public section

/-! The adjusted step R divides q. A support lower bound for R therefore
supplies exactly the M4 input for q. -/
set_option autoImplicit false
set_option maxRecDepth 4096
noncomputable section
namespace RudinMiddle
namespace Marks
variable {K R a : ℕ} (r : Marks K R a)

include r
theorem third (hi : K≤32) (lo : 9≤R.primeFactors.card) (up : R.primeFactors.card≤10) :
    False := by
  have kl := r.many
  have l := r.positive_project (j:=3) (t:=3) (by omega) (by decide) (by decide) (by omega)
  have h := r.paired_project (j:=4) (t:=3) (by decide) (by omega)
    (by decide) (by decide) (by omega)
  by_cases eq : R.primeFactors.card=9
  · have cap := r.cap9 hi eq
    have u := limited (z:=87) 17 24 7429 l r.L_pos lo cap (by decide +kernel)
    have v := limited (z:=2650) 13 24 96577 h r.H_pos lo cap (by decide +kernel)
    exact r.conflict hi u v (by decide +kernel)
  · have lower : 10≤R.primeFactors.card := by omega
    have cap := r.cap10 hi (by omega)
    have u := limited (z:=87) 19 30 12673 l r.L_pos lower cap (by decide +kernel)
    have v := limited (z:=2650) 17 30 215441 h r.H_pos lower cap (by decide +kernel)
    exact r.conflict hi u v (by decide +kernel)

theorem eighteen (hi : K≤219) : 18≤R.primeFactors.card := by
  by_contra! small
  have kl := r.many
  have upper : R.primeFactors.card≤17 := by omega
  by_cases x : K≤32
  · have base := r.five
    have bound := r.ten x upper
    by_cases p : R.primeFactors.card≤5
    · exact r.row positive1 paired1 x base p (by decide) (by decide) (by decide)
        (by omega) (by decide +kernel)
    by_cases q : R.primeFactors.card≤8
    · exact r.row positive2 paired2 x (by omega) q (by decide) (by decide) (by decide)
        (by omega) (by decide +kernel)
    exact r.third x (by omega) bound
  by_cases y : K≤64
  · have base := r.at_least (n:=5) (by omega)
    have bound := r.eleven y upper
    by_cases z : K≤48
    · exact r.row positive4 paired4 z base bound (by decide) (by decide) (by decide)
        (by omega) (by decide +kernel)
    exact r.row positive5 paired5 y base bound (by decide) (by decide) (by decide)
      (by omega) (by decide +kernel)
  have base := r.at_least (n:=6) (by omega)
  by_cases w : K≤112
  · exact r.row positive6 paired6 w base upper (by decide) (by decide) (by decide)
      (by omega) (by decide +kernel)
  exact r.row positive7 paired7 hi base upper (by decide) (by decide) (by decide)
    (by omega) (by decide +kernel)

end Marks

theorem short : RudinWindow.M4 := by
  intro K q a lo hi hq ha cp ne dv n mono thin hits
  obtain ⟨R,rfl,⟨r⟩⟩ := build lo hq ha cp ne dv n mono thin hits
  have pos := r.pos
  exact (r.eighteen hi).trans (Finset.card_le_card
    (Nat.primeFactors_mono (dvd_mul_left R 4) (by positivity)))

end RudinMiddle
