module

public import Pivot.MeanSpread

@[expose] public section

/-! A dyadic bracket loses at most two. At equal orders first take
the quotient of the two terms, whose square is a rational unit. -/
set_option autoImplicit false
noncomputable section
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Beal.Cyclic.Fiber
open Real RudinPivot
open scoped Classical
namespace RudinMean

variable {P : ℕ} [Fact P.Prime] {x y : PadicAlgCl P} {m n : ℕ}

lemma clean_signed (z : ℤ) (hz : z ≠ 0) :
    Clean (z : PadicAlgCl P) (z.natAbs.factorization P) := by
  have u := cleanNat (p:=P) (Int.natAbs_ne_zero.mpr hz)
  rcases le_total 0 z with a|a
  · have e : (z:PadicAlgCl P) = z.natAbs := by
      have j : z = (z.natAbs:ℤ) := by rw [Int.natCast_natAbs,abs_of_nonneg a]
      simpa only [Int.cast_natCast] using congrArg (fun a : ℤ => (a:PadicAlgCl P)) j
    rwa [e]
  have e : (z:PadicAlgCl P) = -(z.natAbs:PadicAlgCl P) := by
    have j : z = -(z.natAbs:ℤ) := by rw [Int.natCast_natAbs,abs_of_nonpos a,neg_neg]
    simpa only [Int.cast_neg,Int.cast_natCast] using congrArg (fun a : ℤ => (a:PadicAlgCl P)) j
  rw [e]
  exact u.neg

lemma unit_quotient (hp : P = 2) (hx : Clean (x^2) m) (hy : Clean (y^2) n)
    (same : padVal x = padVal y) : Loss (x/y) 1 := by
  have e : m=n := by
    have a := valRoot (rfl : x^2=x^2) hx.val.ne
    have b := valRoot (rfl : y^2=y^2) hy.val.ne
    rw [hx.val.padVal] at a
    rw [hy.val.padVal] at b
    exact_mod_cast (show (m:ℝ) = n by linarith)
  subst n
  have h : JExact ((x/y)^2) 0 0 := by rw [div_pow]; exact hx.div hy
  exact (lossAtZero h).root.mono (by norm_num [dy,hp])

lemma two_pair (hp : P = 2) (hx : Loss x 2) (hy : Loss y 2)
    (cx : Clean (x^2) m) (cy : Clean (y^2) n)
    (he : Loss ((x-y)*(x+y)) 1) : Loss (x-y) 2 := by
  have hs : x-y ≠ 0 := left_ne_zero_of_mul he.ne
  have ha : x+y ≠ 0 := right_ne_zero_of_mul he.ne
  by_cases same : padVal x = padVal y
  swap
  · apply hx.sub hy hs
    rw [((vExact_padVal hx.ne).sub_of_ne (vExact_padVal hy.ne) same).padVal]
    linarith
  have u := unit_quotient hp cx cy same
  have v : Loss (1:PadicAlgCl P) 1 := (lossAtZero JExact.one).mono zero_le_one
  have ea : (x/y+1)*y = x+y := by rw [add_mul,div_mul_cancel₀ _ hy.ne,one_mul]
  have es : (x/y-1)*y = x-y := by rw [sub_mul,div_mul_cancel₀ _ hy.ne,one_mul]
  have a : x/y+1 ≠ 0 := left_ne_zero_of_mul (ea.symm ▸ ha : (x/y+1)*y ≠ 0)
  have b : x/y-1 ≠ 0 := left_ne_zero_of_mul (es.symm ▸ hs : (x/y-1)*y ≠ 0)
  have le := valMinEither u.ne one_ne_zero a b
  rw [dy,ite_eq_left hp] at le
  rcases min_le_iff.mp le with t|t
  · have h : Loss (x+y) 2 := by
      rw [← ea]
      exact (u.add v a (by linarith : (1:ℝ) + padVal (x/y+1) -
        min (padVal (x/y)) (padVal (1:PadicAlgCl P)) ≤ 2)).mul hy
    have k := (he.mono (by norm_num : (1:ℝ) ≤ 2)).div h
    rwa [mul_div_cancel_right₀ _ ha] at k
  rw [← es]
  exact (u.sub v b (by linarith : (1:ℝ) + padVal (x/y-1) -
    min (padVal (x/y)) (padVal (1:PadicAlgCl P)) ≤ 2)).mul hy

variable {q L : ℕ} {D : Data q L} {p : Nat.Primes} {d : Idx → Ext p}

lemma scaled_term (hd : D.Roots d) (i j : Idx) :
    ∃ n, Clean (((D.x i : Ext p) * d j)^2) n := by
  rw [mul_pow,hd j,sq]
  have v := cleanNat (p:=p.val) (D.roots i).ne'
  exact ⟨_,(v.mul v).mul (clean_signed _ (D.nz j))⟩

lemma sharp_edge (hd : D.Roots d) (hp : p.val = 2) {i j : Idx} (ij : i ≠ j) :
    Loss (D.edge d i j) 2 := by
  have l (a b : Idx) : Loss ((D.x a:Ext p)*d b) 2 :=
    (hd.termLoss a b).mono (by norm_num [dy,hp])
  obtain ⟨m,cm⟩ := scaled_term hd i j
  obtain ⟨n,cn⟩ := scaled_term hd j i
  apply two_pair hp (l i j) (l j i) cm cn
  change Loss (D.edge d i j * D.mate d i j) 1
  rw [hd.prod,sq]
  have b := lossNat (p:=p.val) D.pos.ne'
  exact (b.mul b).mul (lossInt (D.sep_ne ij))

lemma sharp_two (hd : D.Roots d) (hp : p.val = 2) :
    D.Score d (-3-max 0 (D.w d - 8)/6) := by
  have E := fun {i j : Idx} (ij : i ≠ j) => sharp_edge hd hp ij
  have a : Loss (D.u d) 2 :=
    (E (by decide : (0:Idx) ≠ 1)).mul (E (by decide : (2:Idx) ≠ 3))
  have b : Loss (D.v d) 2 :=
    ((E (by decide : (0:Idx) ≠ 2)).mul (E (by decide : (1:Idx) ≠ 3))).neg
  have c : Loss (D.t d) 2 :=
    (E (by decide : (0:Idx) ≠ 3)).mul (E (by decide : (1:Idx) ≠ 2))
  exact dyadic hp a b c (D.sum d)

lemma width_le_G (hd : D.Roots d) (eb : D.e p = 0) : D.w d ≤ D.G p := by
  have a : 0 ≤ padVal (D.u d) := by
    rw [hd.uv]; exact add_nonneg (hd.ev0 (by decide)) (hd.ev0 (by decide))
  have b : 0 ≤ padVal (D.v d) := by
    rw [hd.vv]; exact add_nonneg (hd.ev0 (by decide)) (hd.ev0 (by decide))
  have c : 0 ≤ padVal (D.t d) := by
    rw [hd.tv]; exact add_nonneg (hd.ev0 (by decide)) (hd.ev0 (by decide))
  have l : 0 ≤ low (padVal (D.u d)) (padVal (D.v d)) (padVal (D.t d)) :=
    le_min a (le_min b c)
  have f {i j : Idx} (ij : i ≠ j) : D.ev d i j ≤ D.gap p i j :=
    by linarith only [hd.prodVal ij,hd.mv0 ij,eb]
  unfold Data.w spread width
  apply (sub_le_self _ (mul_nonneg (by norm_num) l)).trans
  rw [hd.uv,hd.vv,hd.tv,Data.G,sixSum]
  repeat' first | exact f (by decide) | apply add_le_add

end RudinMean
