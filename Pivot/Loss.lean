module

public import OAI.NumberTheory.Beal.Cyclic.FiberNumbers

@[expose] public section
set_option autoImplicit false

noncomputable section
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Beal.Cyclic.Fiber
open Real
open scoped Classical
namespace RudinPivot

/-! Relative first-order bounds in the jet calculus of OpenAI's Beal proof. -/

variable {p : ℕ} [Fact p.Prime] {x y : PadicAlgCl p} {d e a b : ℝ}

/-- The usual valuation is exact. The first-order bound can lose at most d. -/
structure Loss (x : PadicAlgCl p) (d : ℝ) : Prop where
  jet : JExact x (padVal x) (padVal x - d)

lemma lossOf (h : JExact x a (a - d)) : Loss x d := by
  exact ⟨by rwa [h.padVal]⟩

lemma lossAtZero (h : JExact x 0 0) : Loss x 0 := by
  exact ⟨by simpa [h.padVal]⟩

lemma Loss.ne (h : Loss x d) : x ≠ 0 := h.jet.val.ne

lemma Loss.atOrder (h : Loss x d) (ha : padVal x = a) : JExact x a (a - d) :=
  ha ▸ h.jet

lemma Loss.unit (h : Loss x 0) (ha : padVal x = 0) : JExact x 0 0 := by
  simpa using h.atOrder ha

lemma Loss.mono (h : Loss x d) (hd : d ≤ e) : Loss x e :=
  ⟨h.jet.mono (sub_le_sub_left hd _)⟩

lemma Loss.neg (h : Loss x d) : Loss (-x) d := lossOf h.jet.neg

lemma Loss.mul (h : Loss x d) (g : Loss y d) : Loss (x * y) d :=
  lossOf (h.jet.mul_loss g.jet)

lemma Loss.div (h : Loss x d) (g : Loss y d) : Loss (x / y) d :=
  lossOf (h.jet.div_loss g.jet)

lemma Loss.sub (h : Loss x d) (g : Loss y d) (ne : x - y ≠ 0)
    (le : d + padVal (x-y) - min (padVal x) (padVal y) ≤ e) : Loss (x-y) e := by
  refine ⟨((h.jet.bound.sub_min g.jet.bound).exact (vExact_padVal ne)).mono ?_⟩
  apply le_min
  · linarith only [le, min_le_left (padVal x) (padVal y)]
  · linarith only [le, min_le_right (padVal x) (padVal y)]

lemma Loss.add (h : Loss x d) (g : Loss y d) (ne : x + y ≠ 0)
    (le : d + padVal (x+y) - min (padVal x) (padVal y) ≤ e) : Loss (x+y) e := by
  refine ⟨((h.jet.bound.add_min g.jet.bound).exact (vExact_padVal ne)).mono ?_⟩
  apply le_min
  · linarith only [le, min_le_left (padVal x) (padVal y)]
  · linarith only [le, min_le_right (padVal x) (padVal y)]

def dy (p : ℕ) : ℝ := if p = 2 then 1 else 0

lemma dy_nonneg (p : ℕ) : 0 ≤ dy p := by unfold dy; split <;> norm_num

lemma valTwo : VExact p (2 : PadicAlgCl p) (dy p) := VExact.two

lemma Loss.root (h : Loss (x^2) d) : Loss x (d + dy p) := by
  have v : VExact p ((2:ℕ) : PadicAlgCl p) (dy p) := by simpa using (valTwo (p := p))
  have r := h.jet.of_pow v
  rw [sub_sub] at r
  exact lossOf r

lemma Loss.rootOdd (h : Loss (x^2) d) (hp : p ≠ 2) : Loss x d := by
  simpa [dy, hp] using h.root

lemma valNeg (hx : x ≠ 0) : padVal (-x) = padVal x := (vExact_padVal hx).neg.padVal

lemma valMul (hx : x ≠ 0) (hy : y ≠ 0) :
    padVal (x*y) = padVal x + padVal y :=
  ((vExact_padVal hx).mul (vExact_padVal hy)).padVal

lemma valDiv (hx : x ≠ 0) (hy : y ≠ 0) :
    padVal (x/y) = padVal x - padVal y :=
  ((vExact_padVal hx).div (vExact_padVal hy)).padVal

lemma valRoot (hr : x^2 = y) (hy : y ≠ 0) : padVal x = padVal y / 2 := by
  have h : VExact p (x^2) (padVal y) := hr.symm ▸ vExact_padVal hy
  simpa using (h.of_pow (by decide)).padVal

lemma valMin (hx : x ≠ 0) (hy : y ≠ 0) (hn : x + y ≠ 0) :
    min (padVal x) (padVal y) ≤ padVal (x+y) :=
  (vExact_padVal hn).bound_iff.mp
    ((vExact_padVal hx).bound.add_min (vExact_padVal hy).bound)

lemma valMinSub (hx : x ≠ 0) (hy : y ≠ 0) (hn : x - y ≠ 0) :
    min (padVal x) (padVal y) ≤ padVal (x-y) :=
  (vExact_padVal hn).bound_iff.mp
    ((vExact_padVal hx).bound.sub_min (vExact_padVal hy).bound)

lemma valMinEither (hx : x ≠ 0) (hy : y ≠ 0) (ha : x+y ≠ 0) (hs : x-y ≠ 0) :
    min (padVal (x+y)) (padVal (x-y)) ≤ min (padVal x) (padVal y) + dy p := by
  have tx : (x+y)+(x-y) = 2*x := by ring
  have ty : (x+y)-(x-y) = 2*y := by ring
  have a := valMin ha hs (by rw [tx]; exact mul_ne_zero two_ne_zero hx)
  have b := valMinSub ha hs (by rw [ty]; exact mul_ne_zero two_ne_zero hy)
  rw [tx, ((valTwo (p:=p)).mul (vExact_padVal hx)).padVal] at a
  rw [ty, ((valTwo (p:=p)).mul (vExact_padVal hy)).padVal] at b
  rw [add_comm _ (dy p),← min_add_add_left]
  exact le_min a b

/-- If the conjugate product is rational integral, one of the two factors
has bounded cancellation. Division then bounds the other. -/
lemma lossPair (hx : Loss x (1 + dy p)) (hy : Loss y (1 + dy p))
    (he : Loss ((x-y)*(x+y)) 1) : Loss (x-y) (1 + 2*dy p) := by
  have hs : x-y ≠ 0 := left_ne_zero_of_mul he.ne
  have ha : x+y ≠ 0 := right_ne_zero_of_mul he.ne
  have hm := valMinEither hx.ne hy.ne ha hs
  rcases min_le_iff.mp hm with h | h
  · have hu : Loss (x+y) (1 + 2*dy p) := hx.add hy ha (by linarith)
    have hr := (he.mono (show 1 ≤ 1 + 2*dy p by linarith [dy_nonneg p])).div hu
    rwa [mul_div_cancel_right₀ _ ha] at hr
  exact hx.sub hy hs (by linarith)

/-- A zero-loss element after scaling by an integral power of p.
The exponent need not be an optimal description outside the prime. -/
def Clean (x : PadicAlgCl p) (n : ℕ) : Prop :=
  ∃ u : PadicAlgCl p, x = (p : PadicAlgCl p)^n * u ∧ JExact u 0 0

variable {m n : ℕ}

lemma cleanOf (h : JExact x 0 0) : Clean x 0 := ⟨x, by simp, h⟩

lemma Clean.neg (h : Clean x n) : Clean (-x) n := by
  obtain ⟨u,rfl,hu⟩ := h
  exact ⟨-u, by rw [mul_neg], hu.neg⟩

lemma Clean.val (h : Clean x n) : VExact p x (n : ℝ) := by
  obtain ⟨u,rfl,hu⟩ := h
  simpa using ((VExact.self (p := p)).pow n).mul hu.val

lemma Clean.mul (hx : Clean x n) (hy : Clean y m) : Clean (x*y) (n+m) := by
  obtain ⟨u,rfl,hu⟩ := hx
  obtain ⟨v,rfl,hv⟩ := hy
  refine ⟨u*v, by rw [pow_add]; ring, ?_⟩
  simpa using hu.mul hv

lemma Clean.div (hx : Clean x n) (hy : Clean y n) : JExact (x/y) 0 0 := by
  obtain ⟨u,rfl,hu⟩ := hx
  obtain ⟨v,rfl,hv⟩ := hy
  have hp := (VExact.self (p := p)).ne
  rw [mul_div_mul_left _ _ (pow_ne_zero n hp)]
  simpa using hu.div hv

lemma Clean.cancel (h : Clean (x*y) n) (hy : JExact y 0 0) : Clean x n := by
  obtain ⟨u, he, hu⟩ := h
  refine ⟨u/y, ?_, by simpa using hu.div hy⟩
  rw [← mul_div_assoc, ← he, mul_div_cancel_right₀ _ hy.val.ne]

def ordN (p n : ℕ) : ℝ := n.factorization p
def ordZ (p : ℕ) (n : ℤ) : ℝ := ordN p n.natAbs

lemma ordN_nn (p n : ℕ) : 0 ≤ ordN p n := Nat.cast_nonneg _
lemma ordZ_nn (p : ℕ) (n : ℤ) : 0 ≤ ordZ p n := Nat.cast_nonneg _

lemma ordN_cases (p n : ℕ) : ordN p n = 0 ∨ 1 ≤ ordN p n := by
  unfold ordN
  rcases Nat.eq_zero_or_pos (n.factorization p) with e | e
  · simp [e]
  exact Or.inr (by exact_mod_cast e)

lemma ordZ_cases (p : ℕ) (n : ℤ) : ordZ p n = 0 ∨ 1 ≤ ordZ p n :=
  ordN_cases _ _

lemma lossNat {n : ℕ} (hn : n ≠ 0) : Loss (n : PadicAlgCl p) 1 :=
  lossOf (JExact.natCast hn)
lemma lossInt {n : ℤ} (hn : n ≠ 0) : Loss (n : PadicAlgCl p) 1 :=
  lossOf (JExact.intCast hn)

lemma valNat {n : ℕ} (hn : n ≠ 0) : VExact p (n : PadicAlgCl p) (ordN p n) := by
  rw [ordN, Nat.factorization_def n (Fact.out : p.Prime)]
  exact VExact.natCast hn

lemma valInt {n : ℤ} (hn : n ≠ 0) : VExact p (n : PadicAlgCl p) (ordZ p n) := by
  rw [ordZ, ordN, Nat.factorization_def n.natAbs (Fact.out : p.Prime)]
  exact VExact.intCast hn

lemma unitInt {n : ℤ} (hn : n ≠ 0) (h : ordZ p n = 0) :
    JExact (n : PadicAlgCl p) 0 0 :=
  (JBound.intCast n).exact (h ▸ valInt hn)

lemma cleanNat {n : ℕ} (hn : n ≠ 0) : Clean (n : PadicAlgCl p) (n.factorization p) := by
  let k := n.factorization p
  have hv : VExact p (n : PadicAlgCl p) (k : ℝ) := valNat hn
  have div : p^k ∣ n := by
    rw [show k = padicValNat p n from Nat.factorization_def n (Fact.out : p.Prime)]
    exact pow_padicValNat_dvd
  obtain ⟨u,hu⟩ := div
  have un : u ≠ 0 := fun h => hn (by simp [hu,h])
  refine ⟨u, by rw [← Nat.cast_pow, ← Nat.cast_mul, ← hu], (JBound.natCast u).exact ?_⟩
  have he : (n : PadicAlgCl p) = (p : PadicAlgCl p)^k * (u : PadicAlgCl p) :=
    by exact_mod_cast hu
  have hu' := valNat (p:=p) un
  rw [he] at hv
  have z := hv.unique (((VExact.self (p:=p)).pow k).mul hu')
  rwa [show ordN p u = 0 by linarith] at hu'

end RudinPivot
