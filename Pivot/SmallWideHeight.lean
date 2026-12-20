module

public import Pivot.SmallWidePower

@[expose] public section

/-!
The step in the auxiliary Quad already includes the positive dilation h.
For the other hits the interval still has the original coordinates, so
the modular identity needs H multiplied by h and the step divided by h.
-/
set_option autoImplicit false
noncomputable section
namespace RudinEC.Quad

variable (F : Quad)

def scaledAdmissible (h s : ℤ) (m : ℕ) : Prop :=
  ∀ (i : ℤ), IsSquare (F.r^2+i*s) → ∀ (p : ℤ), 0 < p →
    ∀ bits : List Bool, number 1 bits = m →
      hasRoot p (extra F.B (h*F.H) i (chain p F.u F.v F.B bits)) = true

theorem scaled_modular {m : ℕ} {h s : ℤ} (step : F.q = h*s)
    (e : F.P.xRep = (m • F.T).xRep) : F.scaledAdmissible h s m := by
  intro i hit p hp bits size
  apply fifth_mod hp F.Bpos.ne' F.Tx bits (pow_ne_zero _ F.r0.ne') (IsSquare.sq F.r) hit
  rw [size,← e,F.Px]
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,one_mul,Int.cast_pow]
  rw [F.x_relation,step]
  push_cast
  ring

def wideCutoff (L j : ℕ) := Nat.sqrt ((3*6464+200)*4^j/(3*L-200))

end RudinEC.Quad

namespace RudinSmall
open RudinEC

structure WideHeight (b c d M : ℕ) : Prop where
  valid : ∀ F : Quad, F.b = b → F.c = c → F.d = d → |F.q| < 2^3207 →
    ∀ (h s : ℤ), F.q = h*s →
    ∃ m : ℕ, 3 ≤ m ∧ Odd m ∧ m ≤ M ∧ F.scaledAdmissible h s m

theorem wideHeight {b c d M rounds L j : ℕ} {ps : List ℕ}
    (primes : ps.all (fun p => decide p.Prime) = true)
    (signs : SignData.shapeSignsWith b c d ps = true)
    (sat : SmallSat.pairCheck b c d rounds = true)
    (large : 200 < 3*L)
    (floor : Quad.floorTest ((b:ℤ)*((d:ℤ)-c)) ((c:ℤ)*((d:ℤ)-b)) ((b:ℤ)*c) L j)
    (hi : Quad.wideCutoff L j ≤ M) : WideHeight b c d M := by
  constructor
  intro F eb ec ed cap h s step
  rw [← eb,← ec,← ed] at signs sat floor
  have hp : ∀ p ∈ ps, Nat.Prime p := fun p mem =>
    of_decide_eq_true (List.all_eq_true.mp primes p mem)
  have reps := F.representatives_of_filteredSigns hp signs
  obtain ⟨free,gen⟩ := F.odd_conditions rounds sat
  obtain ⟨m,lo,odd,upper,eq⟩ := wide_multiple F.upos F.ult F.vlt
    F.t_nonneg F.X_nonneg F.different reps free gen F.same_class
    (F.lowerHeight L j floor) (F.upperWide cap) large
  exact ⟨m,lo,odd,upper.trans hi,F.scaled_modular step eq⟩

end RudinSmall
