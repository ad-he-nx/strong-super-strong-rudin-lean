module

public import Pivot.BlockSelect
public import Pivot.BlockTangent
public import Pivot.Estimate

@[expose] public section

set_option autoImplicit false
noncomputable section
open Real
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Beal.Cyclic.Fiber
namespace RudinPivot.Block

set_option maxHeartbeats 600000 in
lemma gaps (n : Fin 5 → ℕ) (q : ℕ) (mono : StrictMono n) (A : Data q (n 4 - n 0))
    (d0 : A.D 0 = (n 3 : ℤ) - n 0) (d1 : A.D 1 = (n 3 : ℤ) - n 1)
    (d2 : A.D 2 = (n 3 : ℤ) - n 2) (d3 : A.D 3 = (n 3 : ℤ) - n 4) :
    1.011595 * A.logB + A.logC/2 ≤ 7.04638 * log ((n 4 - n 0 : ℕ) : ℝ) - 5.50 := by
  let a := n 1 - n 0
  let b := n 2 - n 1
  let c := n 3 - n 2
  let d := n 4 - n 3
  have ha : 0 < a := Nat.sub_pos_of_lt (mono (by decide : (0:Fin 5) < 1))
  have hb : 0 < b := Nat.sub_pos_of_lt (mono (by decide : (1:Fin 5) < 2))
  have hc : 0 < c := Nat.sub_pos_of_lt (mono (by decide : (2:Fin 5) < 3))
  have hd : 0 < d := Nat.sub_pos_of_lt (mono (by decide : (3:Fin 5) < 4))
  have e0 : (A.D 0).natAbs = a+b+c := by omega
  have e1 : (A.D 1).natAbs = b+c := by clear e0; omega
  have e2 : (A.D 2).natAbs = c := by clear e0 e1; omega
  have e3 : (A.D 3).natAbs = d := by clear e0 e1 e2; omega
  have f01 : (A.D 1 - A.D 0).natAbs = a := by clear e0 e1 e2 e3; omega
  have f23 : (A.D 3 - A.D 2).natAbs = c+d := by clear e0 e1 e2 e3 f01; omega
  have f02 : (A.D 2 - A.D 0).natAbs = a+b := by clear e0 e1 e2 e3 f01 f23; omega
  have f13 : (A.D 3 - A.D 1).natAbs = b+c+d := by clear e0 e1 e2 e3 f01 f23 f02; omega
  have f03 : (A.D 3 - A.D 0).natAbs = n 4 - n 0 := by clear e0 e1 e2 e3 f01 f23 f02 f13; omega
  have f12 : (A.D 2 - A.D 1).natAbs = b := by clear e0 e1 e2 e3 f01 f23 f02 f13 f03; omega
  have s : a+b+c+d = n 4 - n 0 := by clear e0 e1 e2 e3 f01 f23 f02 f13 f03 f12; omega
  unfold Data.logB Data.logC fourSum sixSum
  simp only [e0,e1,e2,e3,f01,f23,f02,f13,f03,f12]
  simp only [Nat.cast_add]
  exact pattern a b c d (n 4 - n 0 : ℕ) (by exact_mod_cast ha)
    (by exact_mod_cast hb) (by exact_mod_cast hc) (by exact_mod_cast hd) (by exact_mod_cast s)

theorem even_five (n : Fin 5 → ℕ) (q a : ℕ) (hq : 0 < q) (ha : 0 < a) (even : 2 ∣ q)
    (cop : Nat.Coprime q a) (mono : StrictMono n)
    (hits : ∀ i, IsSquare (q * n i + a)) :
    0.011595 * log (q:ℝ) ≤ 7.04638 * log ((n 4 - n 0 : ℕ) : ℝ) + 1.088 +
      max 9 (log (7 * ((n 4 - n 0 : ℕ) : ℝ))) := by
  obtain ⟨A,d0,d1,d2,d3⟩ := penultimate n q a hq ha even cop mono hits
  have h := A.even_of_global (global_of_spectral @Spectral.inequality localBridge) even
  linarith only [h,gaps n q mono A d0 d1 d2 d3]

end RudinPivot.Block
