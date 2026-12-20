module

public import Pivot.SmallGroup
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
The numerical multiplier bound from duplication. The uniform error in the
parallelogram law is existential and cancels from the final inequality.
-/

set_option autoImplicit false
noncomputable section
namespace RudinDescent

variable {G : Type*} [AddCommGroup G] {P T : G} {h : G → ℝ}

theorem mult_error (data : HeightData h) (n : ℕ) :
    ∃ D, ∀ X : G, |h (n • X) - (n:ℝ)^2*h X| ≤ D := by
  induction n using Nat.twoStepInduction with
  | zero => exact ⟨|h 0|, fun X => by simp⟩
  | one => exact ⟨0, fun X => by simp⟩
  | more n a b =>
    obtain ⟨A,hA⟩ := a
    obtain ⟨B,hB⟩ := b
    obtain ⟨C,hC⟩ := data.approx
    refine ⟨C + A + 2*B,fun X => ?_⟩
    have e : (n+1) • X - X = n • X := by rw [add_smul,one_smul,add_sub_cancel_right]
    have f : (n+1) • X + X = (n+2) • X := by
      rw [show n+2 = (n+1)+1 by omega,add_smul (n+1) 1,one_smul]
    specialize hC ((n+1) • X) X
    rw [e,f] at hC
    obtain ⟨c₀,c₁⟩ := abs_le.mp hC
    obtain ⟨a₀,a₁⟩ := abs_le.mp (hA X)
    obtain ⟨b₀,b₁⟩ := abs_le.mp (hB X)
    rw [abs_le]
    push_cast at b₀ b₁ ⊢
    constructor <;> linarith only [a₀,a₁,b₀,b₁,c₀,c₁]

def twice (X : G) : ℕ → G
  | 0 => X
  | i+1 => twice X i + twice X i

lemma twice_add (X : G) (j n : ℕ) :
    twice X (j+n) = twice (twice X j) n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (fun Y : G => Y+Y) ih

lemma twice_mul (X : G) (m n : ℕ) :
    twice (m • X) n = m • twice X n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [twice,smul_add,ih]

def dupError (h : G → ℝ) (T : G) (C : ℝ) : Prop :=
  ∀ i : ℕ, |h (twice T (i+1)) - 4*h (twice T i)| ≤ C

variable {H L C : ℝ}

lemma iter_bound (dup : dupError h T C) (j i : ℕ) :
    4^i * (3*h (twice T j)-C) ≤ 3*h (twice T (j+i))-C ∧
    3*h (twice T (j+i))+C ≤ 4^i * (3*h (twice T j)+C) := by
  induction i with
  | zero => simp
  | succ i ih =>
    obtain ⟨lo,hi⟩ := abs_le.mp (dup (j+i))
    rw [← add_assoc,pow_succ]
    constructor <;> linarith only [lo,hi,ih.1,ih.2]

lemma param_bound {A B D : ℝ} (all : ∀ i : ℕ, 4^i*A ≤ 4^i*B + D) : A ≤ B := by
  by_contra! gt
  have pos := sub_pos.mpr gt
  obtain ⟨n,hn⟩ := exists_nat_gt (D/(A-B))
  have lb : (n:ℝ) + 1 ≤ (4:ℝ)^n := by
    clear hn
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ,Nat.cast_succ]
      linarith only [ih,Nat.cast_nonneg (α:=ℝ) n]
  have big := (div_lt_iff₀ pos).mp (hn.trans_le (by linarith only [lb] : (n:ℝ) ≤ 4^n))
  linarith only [big,all n]

theorem multiplier (data : HeightData h) {m j : ℕ}
    (ht : dupError h T C) (hp : dupError h P C)
    (lo : L ≤ h (twice T j)) (hi : h P ≤ H) (eq : P = m • T) :
    (m:ℝ)^2 * (3*L-C) ≤ 4^j * (3*H+C) := by
  obtain ⟨D,bounded⟩ := mult_error data m
  have c : 0 ≤ C := (abs_nonneg _).trans (ht 0)
  apply param_bound (D:=3*D)
  intro i
  have u := (iter_bound ht j i).1
  have v := (iter_bound hp 0 (j+i)).2
  have w := (abs_le.mp (bounded (twice T (j+i)))).1
  rw [← twice_mul,← eq] at w
  rw [zero_add,show twice P 0=P from rfl,pow_add] at v
  have z : (4:ℝ)^i * (3*L-C) ≤ 3*h (twice T (j+i))-C :=
    (mul_le_mul_of_nonneg_left (by linarith only [lo]) (by positivity)).trans u
  have l := mul_le_mul_of_nonneg_left z (sq_nonneg (m:ℝ))
  have r := mul_le_mul_of_nonneg_left hi (show 0 ≤ (4:ℝ)^j*4^i by positivity)
  linarith only [l,r,w,v,c,mul_nonneg (sq_nonneg (m:ℝ)) c]

theorem small_bound (data : HeightData h) {m j L : ℕ}
    (ht : dupError h T 200) (hp : dupError h P 200)
    (lo : (L:ℝ) ≤ h (twice T j)) (hi : h P ≤ 12064) (eq : P = m • T)
    (pos : 200 < 3*L) :
    m ≤ Nat.sqrt ((3*12064+200)*4^j / (3*L-200)) := by
  have h₁ := multiplier data ht hp lo hi eq
  have h₂ : m^2 * (3*L-200) ≤ (3*12064+200)*4^j := by
    have e : (200:ℕ) ≤ 3*L := pos.le
    have a : ((m^2 * (3*L-200) : ℕ) : ℝ) ≤ (((3*12064+200)*4^j : ℕ) : ℝ) := by
      rw [Nat.cast_mul,Nat.cast_sub e]
      push_cast
      linarith only [h₁]
    exact_mod_cast a
  rw [Nat.le_sqrt]
  apply (Nat.le_div_iff_mul_le (by omega : 0 < 3*L-200)).mpr
  simpa only [sq] using h₂

end RudinDescent
