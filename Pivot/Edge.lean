module

public import Pivot.Cover
public import Pivot.Data

@[expose] public section
set_option autoImplicit false

noncomputable section
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Beal.Cyclic.Fiber
open Real
open scoped Classical
namespace RudinPivot


abbrev Idx := Fin 4
abbrev Sign := Idx → Bool

lemma idxCases : ∀ i : Idx, i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by decide

lemma signCard : Fintype.card Sign = 16 := by simp [Sign,Idx]

/-- Sum over all pairs in matching order. The first two entries of each
pair are ordered to suit the product identity. -/
def sixSum (v : Idx → Idx → ℝ) : ℝ :=
  v 0 1 + v 2 3 + (v 0 2 + v 1 3) + (v 0 3 + v 1 2)

def fourSum (v : Idx → ℝ) : ℝ := v 0 + v 1 + v 2 + v 3

lemma sixSum_nn {v : Idx → Idx → ℝ} (h : ∀ i j, i ≠ j → 0 ≤ v i j) :
    0 ≤ sixSum v := by
  unfold sixSum
  repeat' first | apply add_nonneg | exact h _ _ (by decide)

lemma fourSum_nn {v : Idx → ℝ} (h : ∀ i, 0 ≤ v i) : 0 ≤ fourSum v :=
  add_nonneg (add_nonneg (add_nonneg (h 0) (h 1)) (h 2)) (h 3)

lemma fourSum_cases {v : Idx → ℝ} (h : ∀ i, v i = 0 ∨ 1 ≤ v i) :
    (∀ i, v i = 0) ∨ 1 ≤ fourSum v := by
  by_cases ht : ∀ i, v i = 0
  · exact .inl ht
  right
  push Not at ht
  obtain ⟨i,hi⟩ := ht
  have u := (h i).resolve_left hi
  have nn (j : Idx) : 0 ≤ v j := by rcases h j with e|e <;> linarith
  have h0 := nn 0
  have h1 := nn 1
  have h2 := nn 2
  have h3 := nn 3
  unfold fourSum
  obtain rfl|rfl|rfl|rfl : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := idxCases i
  all_goals linarith

def flip {F : Type} [Neg F] (d : Idx → F) (s : Sign) (i : Idx) : F :=
  bif s i then -d i else d i

def twist (t : Sign) : Equiv.Perm Sign :=
  let f : Sign → Sign := fun s i => bif t i then !(s i) else s i
  have inv : Function.Involutive f := by
    intro s
    funext i
    dsimp [f]
    cases t i <;> simp
  ⟨f,f,inv,inv⟩

lemma flip_flip {F : Type} [AddCommGroup F] (d : Idx → F) (s t : Sign) :
    flip (flip d t) s = flip d (twist t s) := by
  funext i
  cases ht : t i <;> cases hs : s i <;> simp [flip, twist, ht, hs]

namespace Data
variable {q L : ℕ} (D : Data q L)
variable {F K : Type} [Field F] [CharZero F] [Field K] [CharZero K]

def Roots (d : Idx → F) : Prop := ∀ i, d i ^ 2 = (D.D i : F)

def edge (d : Idx → F) (i j : Idx) := (D.x i:F)*d j - (D.x j:F)*d i
def mate (d : Idx → F) (i j : Idx) := (D.x i:F)*d j + (D.x j:F)*d i

def u (d : Idx → F) := D.edge d 0 1 * D.edge d 2 3
def v (d : Idx → F) := -(D.edge d 0 2 * D.edge d 1 3)
def t (d : Idx → F) := D.edge d 0 3 * D.edge d 1 2

def row (d : Idx → Qbar) : Tri := ⟨D.u d,D.v d,D.t d⟩

omit [CharZero F] in
lemma sum (d : Idx → F) : D.u d + D.v d + D.t d = 0 := by
  unfold u v t edge
  ring

lemma sep_ne {i j : Idx} (h : i ≠ j) : D.D j - D.D i ≠ 0 :=
  sub_ne_zero.mpr (D.distinct.ne h.symm)

include D in
lemma largePos : 0 < L := Nat.lt_of_lt_of_le (by decide : 0 < 4) D.wide

lemma eqF (i : Idx) : (D.x i:F)^2 + (q:F)*(D.D i:F) = (D.b:F)^2 := by
  exact_mod_cast D.eqn i

variable {D} {d : Idx → F} {i j : Idx}

lemma Roots.ne (hd : D.Roots d) (i : Idx) : d i ≠ 0 := by
  intro hi
  have ne : (D.D i:F) ≠ 0 := by exact_mod_cast D.nz i
  exact ne (by rw [← hd i,hi]; ring)

omit [CharZero F] in
lemma Roots.flipped (hd : D.Roots d) (s : Sign) : D.Roots (flip d s) := by
  intro i
  unfold RudinPivot.flip
  cases s i <;> simp [hd i]

omit [CharZero F] in
lemma Roots.unique (hd : D.Roots d) {e : Idx → F} (he : D.Roots e) :
    ∃ s : Sign, RudinPivot.flip d s = e := by
  have step (i : Idx) : ∃ b : Bool, (bif b then -d i else d i) = e i := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp ((he i).trans (hd i).symm) with h|h
    · exact ⟨false,h.symm⟩
    · exact ⟨true,h.symm⟩
  choose s hs using step
  exact ⟨s,funext hs⟩

omit [CharZero F] [CharZero K] in
lemma Roots.map (hd : D.Roots d) (σ : F →+* K) : D.Roots (σ ∘ d) := by
  intro i
  simp only [Function.comp_apply, ← map_pow,hd i,map_intCast]

lemma Roots.prod (hd : D.Roots d) (i j : Idx) :
    D.edge d i j * D.mate d i j = (D.b:F)^2*((D.D j-D.D i:ℤ):F) := by
  rw [edge,mate,mul_comm,← sq_sub_sq,mul_pow,mul_pow,hd j,hd i, Int.cast_sub]
  linear_combination (D.D j:F) * D.eqF (F:=F) i - (D.D i:F) * D.eqF (F:=F) j

lemma Roots.prod_ne (hd : D.Roots d) (h : i ≠ j) :
    D.edge d i j * D.mate d i j ≠ 0 := by
  rw [hd.prod]
  exact mul_ne_zero (pow_ne_zero _ (by exact_mod_cast D.pos.ne'))
    (by exact_mod_cast D.sep_ne h)

lemma Roots.e_ne (hd : D.Roots d) (h : i ≠ j) : D.edge d i j ≠ 0 :=
  left_ne_zero_of_mul (hd.prod_ne h)

lemma Roots.m_ne (hd : D.Roots d) (h : i ≠ j) : D.mate d i j ≠ 0 :=
  right_ne_zero_of_mul (hd.prod_ne h)

lemma Roots.u_ne (hd : D.Roots d) : D.u d ≠ 0 :=
  mul_ne_zero (hd.e_ne (by decide)) (hd.e_ne (by decide))

lemma Roots.v_ne (hd : D.Roots d) : D.v d ≠ 0 :=
  neg_ne_zero.mpr (mul_ne_zero (hd.e_ne (by decide)) (hd.e_ne (by decide)))

lemma Roots.t_ne (hd : D.Roots d) : D.t d ≠ 0 :=
  mul_ne_zero (hd.e_ne (by decide)) (hd.e_ne (by decide))

lemma Roots.good {d : Idx → Qbar} (hd : D.Roots d) : (D.row d).Good :=
  ⟨hd.u_ne,hd.v_ne,hd.t_ne,D.sum d⟩

lemma row_map (D : Data q L) (σ : Qbar →+* Qbar) (d : Idx → Qbar) :
    Tri.map σ (D.row d) = D.row (σ ∘ d) := by
  simp [Tri.map,row,u,v,t,edge]

lemma sign_map (σ : F →+* K) (d : Idx → F) (s : Sign) :
    σ ∘ flip d s = flip (σ ∘ d) s := by
  funext i
  simp only [Function.comp_apply,flip]
  cases s i <;> simp

lemma Roots.stable {d : Idx → Qbar} (hd : D.Roots d) (σ : Qbar →+* Qbar)
    (s : Sign) : ∃ t, Tri.map σ (D.row (flip d s)) = D.row (flip d t) := by
  obtain ⟨t,e⟩ := hd.unique ((hd.flipped s).map σ)
  exact ⟨t,by rw [row_map,e]⟩

lemma rootsExist (D : Data q L) : ∃ d : Idx → Qbar, D.Roots d := by
  choose d hd using fun i => IsAlgClosed.exists_pow_nat_eq (D.D i:Qbar) (by decide : 0 < 2)
  exact ⟨d,hd⟩

lemma mapU (D : Data q L) (σ : F →+* K) (d : Idx → F) : σ (D.u d) = D.u (σ ∘ d) := by
  simp [u,edge]
lemma mapV (D : Data q L) (σ : F →+* K) (d : Idx → F) : σ (D.v d) = D.v (σ ∘ d) := by
  simp [v,edge]
lemma mapT (D : Data q L) (σ : F →+* K) (d : Idx → F) : σ (D.t d) = D.t (σ ∘ d) := by
  simp [t,edge]

end Data
end RudinPivot
