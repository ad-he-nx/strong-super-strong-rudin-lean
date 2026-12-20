module

public import Mathlib.Algebra.Module.NatInt
public import Mathlib.Algebra.Ring.Int.Parity
public import Mathlib.Data.Int.GCD
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
An elementary odd-multiple criterion for a group with a Northcott height.
The representatives only have to be known after multiplication by two.
-/
set_option autoImplicit false
noncomputable section
namespace RudinDescent

variable {G : Type*} [AddCommGroup G] {P T : G} {h : G → ℝ}

structure HeightData (h : G → ℝ) : Prop where
  nn : ∀ X, 0 ≤ h X
  finite : ∀ B, {X | h X ≤ B}.Finite
  approx : ∃ C, ∀ X Y, |h (X+Y) + h (X-Y) - 2*(h X+h Y)| ≤ C

/-- If a finite set of representatives suffices modulo 2G, all of the
form εT + D with 2D=0, the heights of those representatives are bounded. -/
def representatives (h : G → ℝ) (T : G) : Prop :=
  ∃ B, ∀ X, ∃ W Y : G, ∃ a : ℤ,
    X-W = (2:ℤ) • Y ∧ (2:ℤ) • W = (2*a) • T ∧ h W ≤ B

lemma shift (data : HeightData h) (rep : representatives h T) (Z : G) :
    ∃ M, h Z ≤ M ∧ ∀ X, h X ≤ M → ∃ Y : G, ∃ a : ℤ, h Y ≤ M ∧
       (2:ℤ) • X = (2:ℤ) • ((2:ℤ) • Y) + (2*a) • T := by
  obtain ⟨B,hB⟩ := rep
  obtain ⟨C,hC⟩ := data.approx
  let M := max (h Z) (B+C+h 0)
  refine ⟨M,le_max_left ..,?_⟩
  intro X le
  obtain ⟨W,Y,a,sub,dbl,bound⟩ := hB X
  refine ⟨Y,a,?_,?_⟩
  · have a₁ := (abs_le.mp (hC X W)).2
    have a₂ := (abs_le.mp (hC Y Y)).1
    rw [sub,two_smul] at a₁
    rw [sub_self] at a₂
    linarith only [a₁,a₂,le,bound,data.nn (X+W),data.nn 0,
      show B+C+h 0 ≤ M from le_max_right ..]
  rw [← sub,← dbl,smul_sub,sub_add_cancel]

lemma tower (data : HeightData h) (rep : representatives h T) (dbl : ∃ Z, P-T = (2:ℤ) • Z) :
    ∃ M, ∀ i : ℕ, ∃ X : G, ∃ b : ℤ,
      h X ≤ M ∧ P = ((2:ℤ)^i) • ((2:ℤ) • X) + (2*b+1) • T := by
  obtain ⟨Z,hZ⟩ := dbl
  obtain ⟨M,mZ,step⟩ := shift data rep Z
  refine ⟨M,?_⟩
  intro i
  induction i with
  | zero => exact ⟨Z,0,mZ,by simp [← hZ]⟩
  | succ i ih =>
    obtain ⟨X,b,hx,eq⟩ := ih
    obtain ⟨Y,a,hy,move⟩ := step X hx
    refine ⟨Y,(2:ℤ)^i*a+b,hy,?_⟩
    rw [eq,move,smul_add,← mul_smul,← mul_smul ((2:ℤ)^i) (2*a),add_assoc,← add_smul,pow_succ]
    congr 2
    ring

lemma relation_at {i j : ℕ} {X : G} {a b : ℤ} (lt : i < j)
    (e : P = ((2:ℤ)^i) • ((2:ℤ) • X) + (2*a+1) • T)
    (f : P = ((2:ℤ)^j) • ((2:ℤ) • X) + (2*b+1) • T) :
    ∃ m n : ℤ, Odd m ∧ Odd n ∧ m • P = n • T := by
  let r : ℤ := 2^(j-i)
  have hr : r * 2^i = (2:ℤ)^j := by rw [show r = 2^(j-i) from rfl,← pow_add,Nat.sub_add_cancel lt.le]
  have even : r = 2 * (2:ℤ)^(j-i-1) := by
    rw [← pow_succ',show j-i-1+1 = j-i by omega]
  refine ⟨r-1,r*(2*a+1)-(2*b+1),?_,?_,?_⟩
  · exact ⟨2^(j-i-1)-1,by rw [even]; ring⟩
  · exact ⟨2^(j-i-1)*(2*a+1)-b-1,by rw [even]; ring⟩
  rw [sub_smul,one_smul]
  calc
    _ = r • ((2:ℤ)^i • ((2:ℤ) • X) + (2*a+1) • T) -
          ((2:ℤ)^j • ((2:ℤ) • X) + (2*b+1) • T) := by rw [← e,← f]
    _ = _ := by
      rw [smul_add,← mul_smul,hr,add_sub_add_left_eq_sub,← mul_smul,sub_smul]

theorem relation (data : HeightData h) (rep : representatives h T) (dbl : ∃ Z, P-T = (2:ℤ) • Z) :
    ∃ m n : ℤ, Odd m ∧ Odd n ∧ m • P = n • T := by
  obtain ⟨M,H⟩ := tower data rep dbl
  choose X b hX hP using H
  let S := {Y | h Y ≤ M}
  let : Finite S := (data.finite M).to_subtype
  let v : ℕ → S := fun i => ⟨X i,hX i⟩
  obtain ⟨i,j,ne,e⟩ := Finite.exists_ne_map_eq_of_infinite v
  have eq : X i = X j := congrArg Subtype.val e
  rcases ne.lt_or_gt with lt | lt
  · exact relation_at lt (hP i) (by rw [eq]; exact hP j)
  exact relation_at lt (hP j) (by rw [← eq]; exact hP i)

def noOddTorsion (G : Type*) [AddCommGroup G] : Prop :=
  ∀ (d : ℤ) (X : G), Odd d → d • X = 0 → X = 0

def saturated (T : G) : Prop :=
  ∀ (m : ℤ) (X : G), Odd m → m • X = T → X = T ∨ X = -T

lemma cancel_odd (free : noOddTorsion G) {d : ℤ} (odd : Odd d)
    {X Y : G} (eq : d • X = d • Y) : X = Y := by
  exact sub_eq_zero.mp (free d (X-Y) odd (by rw [smul_sub,eq,sub_self]))

lemma common_source (free : noOddTorsion G)
    {m n : ℤ} (om : Odd m) (on : Odd n) (rel : m • P = n • T) :
    ∃ (X : G) (u v : ℤ), Odd u ∧ Odd v ∧ u • X = T ∧ v • X = P := by
  let d : ℤ := Int.gcd m n
  let a := Int.gcdA m n
  let b := Int.gcdB m n
  have bezout : d = m*a + n*b := Int.gcd_eq_gcd_ab m n
  obtain ⟨u,eu⟩ := (show d ∣ m from Int.gcd_dvd_left m n)
  obtain ⟨v,ev⟩ := (show d ∣ n from Int.gcd_dvd_right m n)
  have hm := Int.odd_mul.mp (show Odd (d*u) by rwa [← eu])
  have hn := Int.odd_mul.mp (show Odd (d*v) by rwa [← ev])
  let X := a • T + b • P
  refine ⟨X,u,v,hm.2,hn.2,cancel_odd free hm.1 ?_,cancel_odd free hm.1 ?_⟩
  · rw [← mul_smul,← eu,bezout,add_smul]
    change m • (a • T + b • P) = _
    rw [smul_add,← mul_smul,← mul_smul,mul_comm m b,mul_smul b,rel,
      ← mul_smul,mul_comm b n]
  rw [← mul_smul,← ev,bezout,add_smul]
  change n • (a • T + b • P) = _
  rw [smul_add,← mul_smul,← mul_smul,mul_comm n a,mul_smul a,← rel,
    ← mul_smul,mul_comm a m]

theorem odd_multiple (data : HeightData h) (rep : representatives h T)
    (free : noOddTorsion G) (sat : saturated T) (dbl : ∃ Z, P-T = (2:ℤ) • Z) :
    ∃ n : ℤ, Odd n ∧ P = n • T := by
  obtain ⟨m,n,hm,hn,rel⟩ := relation data rep dbl
  obtain ⟨X,u,v,hu,hv,a,b⟩ := common_source free hm hn rel
  rcases sat u X hu a with e|e
  · exact ⟨v,hv,by rw [← b,e]⟩
  exact ⟨-v,hv.neg,by rw [← b,e,smul_neg,neg_smul]⟩

end RudinDescent
