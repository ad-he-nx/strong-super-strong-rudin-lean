module

public import Pivot.Values

@[expose] public section
set_option autoImplicit false

noncomputable section
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Beal.Cyclic.Fiber
open Real
open scoped Classical
namespace RudinPivot


namespace Data
variable {q L : ℕ} {D : Data q L} {p : Nat.Primes} {d : Idx → Ext p}
variable {i j : Idx}

def Z (D : Data q L) (d : Idx → Ext p) (i : Idx) : Ext p := D.x i / d i

lemma qUnit (hi : D.R p < 2*D.e p) : VExact p.val (q:Ext p) 0 := by
  have b : D.b.factorization p.val ≠ 0 := by
    intro h
    have x := D.Rnn p
    simp [e,ordN,h] at hi
    linarith
  have g : ¬p.val ∣ q := by
    intro h
    have k := Nat.dvd_gcd h (Nat.dvd_of_factorization_pos b)
    rw [D.cop.gcd_eq_one] at k
    exact p.property.ne_one (Nat.eq_one_of_dvd_one k)
  have hv := valNat (p:=p.val) D.step.ne'
  simpa [ordN,Nat.factorization_eq_zero_of_not_dvd g] using hv

lemma Roots.closeSq (hd : D.Roots d) (hi : D.R p < 2*D.e p) (i : Idx) :
    ‖D.Z d i ^ 2 + (q:Ext p)‖ < 1 := by
  have e : D.Z d i ^ 2 + (q:Ext p) = (D.b:Ext p)^2 / (D.D i:Ext p) := by
    have n : (D.D i:Ext p) ≠ 0 := by exact_mod_cast D.nz i
    rw [Z,div_pow,hd i,← D.eqF (F:=Ext p) i,add_div,mul_div_cancel_right₀ _ n]
  rw [e]
  have v := ((valNat (p:=p.val) D.pos.ne').pow 2).div (valInt (D.nz i))
  have h : 0 < (2:ℕ) * ordN p.val D.b - ordZ p.val (D.D i) := by
    push_cast
    exact sub_pos.mpr ((D.rLe p i).trans_lt hi)
  simpa using (VExact.one (p:=p.val)).norm_lt v.bound h

lemma Roots.refUnit (hd : D.Roots d) (hi : D.R p < 2*D.e p) :
    ‖D.Z d 0‖ = 1 := by
  have t := hd.closeSq hi 0
  have v : ‖-(q:Ext p)‖ = 1 := by rw [norm_neg,qUnit hi]; simp
  have s : ‖D.Z d 0 ^ 2‖ = 1 := by
    have lt : ‖D.Z d 0 ^ 2 + (q:Ext p)‖ < ‖-(q:Ext p)‖ := by rwa [v]
    rw [show D.Z d 0 ^ 2 = -(q:Ext p) + (D.Z d 0 ^ 2 + (q:Ext p)) by ring,
      IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm lt.ne',max_eq_left lt.le,v]
  rw [norm_pow] at s
  nlinarith [norm_nonneg (D.Z d 0)]

lemma Roots.pick (hd : D.Roots d) (hi : D.R p < 2*D.e p) (i : Idx) :
    ∃ b : Bool, ‖(bif b then -D.Z d i else D.Z d i) - D.Z d 0‖ < 1 := by
  let z := D.Z d
  have t : ‖z i ^ 2 - z 0 ^ 2‖ < 1 := by
    rw [show z i ^ 2 - z 0 ^ 2 = (z i ^ 2 + (q:Ext p)) + -(z 0 ^ 2 + (q:Ext p)) by ring]
    exact (IsUltrametricDist.norm_add_le_max ..).trans_lt
      (max_lt (hd.closeSq hi i) (by rw [norm_neg]; exact hd.closeSq hi 0))
  rw [sq_sub_sq,norm_mul] at t
  by_cases u : ‖z i - z 0‖ < 1
  · exact ⟨false,u⟩
  have v : ‖z i + z 0‖ < 1 := by
    by_contra! h
    have a := mul_le_mul (le_of_not_gt u) h (by norm_num) (norm_nonneg _)
    linarith
  refine ⟨true,?_⟩
  change ‖-z i - z 0‖ < 1
  rwa [show -z i - z 0 = -(z i + z 0) by ring,norm_neg]

def Aligned (D : Data q L) (d : Idx → Ext p) : Prop :=
  ∀ i j, D.mv d i j = (D.r p i + D.r p j)/2

lemma Roots.align (hd : D.Roots d) (hp : p.val ≠ 2) (hi : D.R p < 2*D.e p) :
    ∃ s : Sign, D.Aligned (flip d s) := by
  choose s hs using hd.pick hi
  let f := flip d s
  let z := D.Z d 0
  have t (i : Idx) : ‖D.Z f i - z‖ < 1 := by
    have e : D.Z f i = (bif s i then -D.Z d i else D.Z d i) := by
      unfold Z f flip
      cases s i <;> simp [div_neg]
    rw [e]
    exact hs i
  have two : ‖2*z‖ = 1 := by
    rw [norm_mul,hd.refUnit hi,valTwo]
    simp [dy,hp]
  have r (i j : Idx) : VExact p.val (D.Z f i + D.Z f j) 0 := by
    let err := (D.Z f i - z) + (D.Z f j - z)
    have lt : ‖err‖ < ‖2*z‖ := by
      rw [two]
      exact (IsUltrametricDist.norm_add_le_max ..).trans_lt (max_lt (t i) (t j))
    rw [VExact,show D.Z f i + D.Z f j = 2*z+err by unfold err; ring,
      IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm lt.ne',max_eq_left lt.le,two]
    simp
  refine ⟨s,fun i j => ?_⟩
  have hf := hd.flipped s
  have ni : f i ≠ 0 := hf.ne i
  have nj : f j ≠ 0 := hf.ne j
  have h : D.mate f i j = f i*f j*(D.Z f i + D.Z f j) := by
    unfold mate Z
    field_simp
  change padVal (D.mate f i j) = _
  rw [h,valMul (mul_ne_zero ni nj) (r i j).ne,valMul ni nj,(r i j).padVal]
  dsimp [f]
  rw [hf.valRad,hf.valRad]
  ring

lemma Aligned.same (h : D.Aligned d) (s : Sign) (eq : s i = s j) :
    D.mv (flip d s) i j = (D.r p i + D.r p j)/2 := by
  have e : D.mate (flip d s) i j = (bif s j then -D.mate d i j else D.mate d i j) := by
    unfold mate flip
    rw [eq]
    cases s j <;> simp
    ring
  rw [mv,e,← h]
  cases s j <;> simp [mv,padVal]

lemma Aligned.opp (h : D.Aligned d) (s : Sign) (ne : s i ≠ s j) :
    D.ev (flip d s) i j = (D.r p i + D.r p j)/2 := by
  have e : D.edge (flip d s) i j = (bif s j then -D.mate d i j else D.mate d i j) := by
    unfold edge mate flip
    cases hi : s i <;> cases hj : s j <;> simp_all only [Bool.cond_true,Bool.cond_false]
    all_goals first | exact False.elim (ne rfl) | ring
  rw [ev,e,← h]
  cases s j <;> simp [mv,padVal]

end Data
end RudinPivot
