module

public import Pivot.SmallKummerPair
public import Pivot.SmallQuartetHeight
public import Pivot.SmallLadder

@[expose] public section

/-!
Bridge from a signed quartet to the modular tests on odd multipliers.
The finite-class, torsion and saturation obligations are still separate.
-/
set_option autoImplicit false
noncomputable section
namespace RudinEC.Quad
open RudinDescent

variable (F : Quad)

lemma same_class : ∃ Y, F.P - F.T = (2:ℤ) • Y := by
  have f : (0:ℚ) < F.B := by exact_mod_cast F.Bpos
  have g : (0:ℚ) < F.u := by exact_mod_cast F.upos
  have e := F.xp
  have hx : F.x ≠ -(F.u:ℚ) := ne_of_gt (by linarith only [g,e])
  have hb : (F.B:ℚ) ≠ -(F.u:ℚ) := ne_of_gt (by linarith only [f,g])
  apply (K_pair_iff F.upos F.ult _ _).mp
  unfold P T
  simp only [K_some,Kx_zero,Kx_one, if_neg f.ne',if_neg e.ne',if_neg hx,if_neg hb]
  have b : (F.B:ℚ)+F.u = (F.b:ℚ)*F.d := by unfold B u; push_cast; ring
  constructor
  · exact ⟨(F.B:ℚ)*(F.w/F.r),by unfold x; ring⟩
  rw [F.plus_u,b]
  exact ⟨(F.b:ℚ)*F.d*(F.t/F.r),by ring⟩

lemma X_nonneg : 0 ≤ X F.P := by
  have h := F.Bpos
  exact (rep_scale_pos F.P_rep (by positivity) (sq_nonneg _)).1

lemma t_nonneg : 0 ≤ X F.T := by
  have p : Rep F.T F.B 1 := ⟨1,one_ne_zero,by rw [Tx]; simp,by rw [Tx]; simp⟩
  exact (rep_scale_pos p F.Bpos.le (by decide)).1

def admissible (m : ℕ) : Prop :=
  ∀ (i : ℤ), IsSquare (F.r^2+i*F.q) → ∀ (p : ℤ), 0 < p →
    ∀ bits : List Bool, number 1 bits = m →
      hasRoot p (extra F.B F.H i (chain p F.u F.v F.B bits)) = true

theorem modular {m : ℕ} (e : F.P.xRep = (m • F.T).xRep) : F.admissible m := by
  intro i hit p hp bits size
  apply fifth_mod hp F.Bpos.ne' F.Tx bits (pow_ne_zero _ F.r0.ne') (IsSquare.sq F.r) hit
  rw [size,← e,F.Px]
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,one_mul,Int.cast_pow]
  exact F.x_relation

def cutoff (L j : ℕ) := Nat.sqrt ((3*12064+200)*4^j/(3*L-200))

def floorTest (U V B : ℤ) (L j : ℕ) : Prop :=
  let m := exactDouble U V B 1 j
  2^L * Int.gcd m.1 m.2 ≤ max m.1.natAbs m.2.natAbs

theorem sieve (reps : representatives ht F.T) (free : noOddTorsion (E F.u F.v).Point)
    (sat : saturated F.T) (L j : ℕ) (large : 200 < 3*L)
    (cert : floorTest F.u F.v F.B L j) :
    ∃ m : ℕ, 3 ≤ m ∧ Odd m ∧ m ≤ cutoff L j ∧ F.admissible m := by
  obtain ⟨m,lo,odd,hi,eq⟩ := bounded_multiple F.upos F.ult F.vlt
    F.t_nonneg F.X_nonneg F.different reps free sat F.same_class
    (F.lowerHeight L j cert) F.upperHeight large
  exact ⟨m,lo,odd,hi,F.modular eq⟩

end RudinEC.Quad
