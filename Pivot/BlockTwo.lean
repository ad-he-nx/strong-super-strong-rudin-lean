module

public import Pivot.Two

@[expose] public section

/-! Dyadic improvement of the five-hit estimate at even step.
Average over all six edge orders.
For each edge use the parity obstruction on just that triangle.
-/
set_option autoImplicit false
noncomputable section
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Beal.Cyclic.Fiber
open Real
open scoped Classical
namespace RudinPivot.Data
variable {q L : ℕ} {D : Data q L} {p : Nat.Primes} {d : Idx → Ext p}

lemma dyadic_even (z : ℤ) (nz : z ≠ 0) (dv : 2 ∣ z) : 1 ≤ ordZ 2 z := by
  have a : 2 ∣ z.natAbs := Int.natAbs_dvd_natAbs.mpr dv
  have h := Nat.prime_two.factorization_pos_of_dvd (Int.natAbs_ne_zero.mpr nz) a
  unfold ordZ ordN
  exact_mod_cast (show 1 ≤ z.natAbs.factorization 2 from h)

lemma dyadic_triangle (D : Data q L) (hp : p.val = 2) {i j : Idx} (ij : i ≠ j) :
    1 ≤ D.r p i + D.r p j + D.gap p i j := by
  have u := D.rnn p i
  have v := D.rnn p j
  have w := D.gnn p i j
  have par : 2 ∣ D.D i ∨ 2 ∣ D.D j ∨ 2 ∣ D.D j - D.D i := by omega
  unfold r at u v ⊢
  unfold gap at w ⊢
  rw [hp] at u v w ⊢
  rcases par with a|a|a
  · linarith only [v,w,dyadic_even _ (D.nz i) a]
  · linarith only [u,w,dyadic_even _ (D.nz j) a]
  · linarith only [u,v,dyadic_even _ (D.sep_ne ij) a]

lemma dyadic_bonus (D : Data q L) (hp : p.val = 2) :
    2 ≤ 1.011595 * D.R p + (5/12) * D.G p := by
  have hot : 6 ≤ 3*D.R p + D.G p := by
    unfold R G fourSum sixSum
    have a {i j : Idx} (ij : i ≠ j) := D.dyadic_triangle hp ij
    linarith only [a (i:=0) (j:=1) (by decide),a (i:=0) (j:=2) (by decide),
      a (i:=0) (j:=3) (by decide),a (i:=1) (j:=2) (by decide),
      a (i:=1) (j:=3) (by decide),a (i:=2) (j:=3) (by decide)]
  linarith only [hot,D.Gnn p,D.Rnn p]

lemma even_e (D : Data q L) (hp : p.val = 2) (even : 2 ∣ q) : D.e p = 0 := by
  have odd : ¬ 2 ∣ D.b := fun dv => by
    have k := Nat.dvd_gcd even dv
    rw [D.cop.gcd_eq_one] at k
    exact Nat.prime_two.ne_one (Nat.eq_one_of_dvd_one k)
  simp [e,ordN,hp,Nat.factorization_eq_zero_of_not_dvd odd]

lemma Roots.dyadic_spread (hd : D.Roots d) : D.w d ≤ sixSum (D.ev d) := by
  have m : 0 ≤ low (padVal (D.u d)) (padVal (D.v d)) (padVal (D.t d)) := by
    rw [low,hd.uv,hd.vv,hd.tv]
    repeat' first | apply le_min | apply add_nonneg | exact hd.ev0 (by decide)
  unfold w spread width
  apply (sub_le_self _ (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) m)).trans
  rw [hd.uv,hd.vv,hd.tv]
  exact le_rfl

def blockGain (D : Data q L) (p : Nat.Primes) :=
  D.Bterm p - if p.val = 2 then 2 else 0

lemma Roots.blockEarn (hd : D.Roots d) (even : 2 ∣ q) : D.Earn d (D.blockGain p) := by
  by_cases hp : p.val = 2
  · have z := D.even_e hp even
    refine ⟨fun s => -4 - sixSum (D.ev (flip d s)) / 6,?_,?_⟩
    · intro s
      have f := hd.flipped s
      obtain ⟨u,v,t⟩ := f.loss (show 1+2*dy p.val = 3 by norm_num [dy,hp])
      apply (seenTwo hp u v t).mono
      linarith only [f.dyadic_spread]
    rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,signCard,nsmul_eq_mul]
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul,hd.evMean z,blockGain,ite_eq_left hp,Bterm,z]
    push_cast
    linarith only [D.dyadic_bonus hp]
  rw [blockGain,ite_eq_right hp,sub_zero]
  exact hd.odd hp

lemma Roots.localBlock {d : Idx → Qbar} (hd : D.Roots d) (even : 2 ∣ q)
    (p : Nat.Primes) (σ : Qbar →+* Ext p) :
    ∃ f : Sign → ℝ, (∀ s, At p σ (D.row (flip d s)) (f s)) ∧ 16*D.blockGain p ≤ ∑ s, f s := by
  obtain ⟨f,h,g⟩ := (hd.map σ).blockEarn even
  refine ⟨f,?_,g⟩
  intro s
  simp only [At,row,mapU,mapV,mapT,sign_map]
  exact h s

end RudinPivot.Data
