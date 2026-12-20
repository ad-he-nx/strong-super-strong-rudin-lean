module

public import Pivot.Edge

@[expose] public section
set_option autoImplicit false

noncomputable section
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Beal.Cyclic.Fiber
open Real
open scoped Classical
namespace RudinPivot


namespace Data
variable {q L : ℕ} (D : Data q L)
variable {i j : Idx}

def r (p : Nat.Primes) (i : Idx) := ordZ p.val (D.D i)
def gap (p : Nat.Primes) (i j : Idx) := ordZ p.val (D.D j - D.D i)
def e (p : Nat.Primes) := ordN p.val D.b
def R (p : Nat.Primes) := fourSum (D.r p)
def G (p : Nat.Primes) := sixSum (D.gap p)

def Bterm (p : Nat.Primes) := 0.02319 * D.e p - 1.011595 * D.R p - D.G p / 2

lemma rnn (p : Nat.Primes) (i : Idx) : 0 ≤ D.r p i := ordZ_nn ..
lemma gnn (p : Nat.Primes) (i j : Idx) : 0 ≤ D.gap p i j := ordZ_nn ..
lemma Gnn (p : Nat.Primes) : 0 ≤ D.G p := sixSum_nn (fun i j _ => D.gnn p i j)
lemma Rnn (p : Nat.Primes) : 0 ≤ D.R p := fourSum_nn (D.rnn p)
lemma enn (p : Nat.Primes) : 0 ≤ D.e p := ordN_nn ..

lemma rLe (p : Nat.Primes) (i : Idx) : D.r p i ≤ D.R p := by
  unfold R fourSum
  obtain rfl|rfl|rfl|rfl : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := idxCases i
  all_goals linarith [D.rnn p 0, D.rnn p 1,D.rnn p 2,D.rnn p 3]

variable {p : Nat.Primes}

abbrev ev (d : Idx → Ext p) (i j : Idx) := padVal (D.edge d i j)
abbrev mv (d : Idx → Ext p) (i j : Idx) := padVal (D.mate d i j)
abbrev w (d : Idx → Ext p) := spread p (D.u d) (D.v d) (D.t d)
abbrev Score (d : Idx → Ext p) (a : ℝ) := Seen p (D.u d) (D.v d) (D.t d) a

variable {D} {d : Idx → Ext p}

lemma Roots.valRad (hd : D.Roots d) (i : Idx) : padVal (d i) = D.r p i / 2 := by
  have h := valInt (p:=p.val) (D.nz i)
  rw [valRoot (hd i) h.ne,h.padVal]
  rfl

lemma Roots.valTerm (hd : D.Roots d) (i j : Idx) :
    padVal ((D.x i : Ext p) * d j) = ordN p.val (D.x i) + D.r p j / 2 := by
  have h := valNat (p:=p.val) (D.roots i).ne'
  rw [valMul h.ne (hd.ne j),h.padVal,hd.valRad]

lemma Roots.termNe (hd : D.Roots d) (i j : Idx) : (D.x i : Ext p)*d j ≠ 0 :=
  mul_ne_zero (by exact_mod_cast (D.roots i).ne') (hd.ne j)

lemma Roots.ev0 (hd : D.Roots d) (ij : i ≠ j) : 0 ≤ D.ev d i j := by
  have h := valMinSub (hd.termNe i j) (hd.termNe j i) (hd.e_ne ij)
  rw [hd.valTerm, hd.valTerm] at h
  apply le_trans _ h
  exact le_min (add_nonneg (ordN_nn ..) (div_nonneg (D.rnn ..) (by norm_num : (0:ℝ) ≤ 2)))
    (add_nonneg (ordN_nn ..) (div_nonneg (D.rnn ..) (by norm_num : (0:ℝ) ≤ 2)))

lemma Roots.mv0 (hd : D.Roots d) (ij : i ≠ j) : 0 ≤ D.mv d i j := by
  have h := valMin (hd.termNe i j) (hd.termNe j i) (hd.m_ne ij)
  rw [hd.valTerm,hd.valTerm] at h
  exact (le_min (add_nonneg (ordN_nn ..) (div_nonneg (D.rnn ..) (by norm_num : (0:ℝ) ≤ 2)))
    (add_nonneg (ordN_nn ..) (div_nonneg (D.rnn ..) (by norm_num : (0:ℝ) ≤ 2)))).trans h

lemma Roots.prodVal (hd : D.Roots d) (ij : i ≠ j) :
    D.ev d i j + D.mv d i j = 2*D.e p + D.gap p i j := by
  have eq := ((valNat (p:=p.val) D.pos.ne').pow 2).mul (valInt (D.sep_ne ij))
  rw [← hd.prod] at eq
  rw [ev,mv,← valMul (hd.e_ne ij) (hd.m_ne ij),eq.padVal]
  push_cast
  rfl

lemma Roots.uv (hd : D.Roots d) :
    padVal (D.u d) = D.ev d 0 1 + D.ev d 2 3 :=
  valMul (hd.e_ne (by decide)) (hd.e_ne (by decide))

lemma Roots.vv (hd : D.Roots d) :
    padVal (D.v d) = D.ev d 0 2 + D.ev d 1 3 := by
  rw [v,valNeg (mul_ne_zero (hd.e_ne (by decide)) (hd.e_ne (by decide)))]
  exact valMul (hd.e_ne (by decide)) (hd.e_ne (by decide))

lemma Roots.tv (hd : D.Roots d) :
    padVal (D.t d) = D.ev d 0 3 + D.ev d 1 2 :=
  valMul (hd.e_ne (by decide)) (hd.e_ne (by decide))

lemma Roots.radLoss (hd : D.Roots d) (i : Idx) : Loss (d i) (1 + dy p.val) := by
  have t : Loss (d i ^ 2) 1 := by rw [hd i]; exact lossInt (D.nz i)
  exact t.root

lemma Roots.termLoss (hd : D.Roots d) (i j : Idx) :
    Loss ((D.x i:Ext p)*d j) (1 + dy p.val) :=
  ((lossNat (D.roots i).ne').mono (le_add_of_nonneg_right (dy_nonneg p.val))).mul
    (hd.radLoss j)

lemma Roots.edgeLoss (hd : D.Roots d) (ij : i ≠ j) :
    Loss (D.edge d i j) (1 + 2 * dy p.val) := by
  apply lossPair (hd.termLoss i j) (hd.termLoss j i)
  change Loss (D.edge d i j * D.mate d i j) 1
  rw [hd.prod,sq]
  have b := lossNat (p:=p.val) D.pos.ne'
  exact (b.mul b).mul (lossInt (D.sep_ne ij))

lemma Roots.loss (hd : D.Roots d) {a : ℝ} (eq : 1 + 2 * dy p.val = a) :
    Loss (D.u d) a ∧ Loss (D.v d) a ∧ Loss (D.t d) a := by
  rw [← eq]
  unfold u v t
  exact ⟨(hd.edgeLoss (by decide)).mul (hd.edgeLoss (by decide)),
    ((hd.edgeLoss (by decide)).mul (hd.edgeLoss (by decide))).neg,
    (hd.edgeLoss (by decide)).mul (hd.edgeLoss (by decide))⟩

lemma Roots.charged (hd : D.Roots d) (hp : p.val ≠ 2) :
    D.Score d (0.01546 * D.w d - 1) := by
  obtain ⟨x,y,z⟩ := hd.loss (show 1+2*dy p.val = 1 by simp [dy,hp])
  exact seenCharged hp x y z (D.sum d)

lemma Roots.deep (hd : D.Roots d) (hp : p.val ≠ 2) (big : 4 ≤ D.w d) :
    D.Score d (0.01546 * D.w d) := by
  obtain ⟨x,y,z⟩ := hd.loss (show 1+2*dy p.val = 1 by simp [dy,hp])
  exact seenDeep hp x y z (D.sum d) big

lemma Roots.cleanRad (hd : D.Roots d) (hp : p.val ≠ 2) (h : ∀ i, D.r p i = 0)
    (i : Idx) : JExact (d i) 0 0 := by
  have e := unitInt (p:=p.val) (D.nz i) (h i)
  rw [← hd i] at e
  exact ((lossAtZero e).rootOdd hp).unit (by rw [hd.valRad,h i]; norm_num)

lemma Roots.cleanBr (hd : D.Roots d) (hp : p.val ≠ 2) (h : ∀ i, D.r p i = 0) :
    ∀ i j, JBound (D.edge d i j) 0 0 ∧ JBound (D.mate d i j) 0 0 := by
  have f (i j : Idx) : JBound ((D.x i:Ext p)*d j) 0 0 := by
    simpa using (JBound.natCast (D.x i)).mul (hd.cleanRad hp h j).bound
  exact fun i j => ⟨by simpa [edge] using (f i j).sub_min (f j i),
    by simpa [mate] using (f i j).add_min (f j i)⟩

lemma Roots.unitEdge (hd : D.Roots d) (hp : p.val ≠ 2) (h : ∀ i, D.r p i = 0)
    (ij : i ≠ j) (zero : D.ev d i j = 0) : Clean (D.edge d i j) 0 := by
  apply cleanOf
  refine (hd.cleanBr hp h i j).1.exact ?_
  have t := vExact_padVal (hd.e_ne ij)
  rwa [show padVal (D.edge d i j) = 0 from zero] at t

lemma Roots.unitOther (hd : D.Roots d) (hp : p.val ≠ 2) (h : ∀ i, D.r p i = 0)
    (ij : i ≠ j) (zero : D.mv d i j = 0) : JExact (D.mate d i j) 0 0 := by
  refine (hd.cleanBr hp h i j).2.exact ?_
  have t := vExact_padVal (hd.m_ne ij)
  rwa [show padVal (D.mate d i j) = 0 from zero] at t

lemma Roots.cleanLike (hd : D.Roots d) (hp : p.val ≠ 2) (h : ∀ i, D.r p i = 0)
    (ij : i ≠ j) (zero : D.mv d i j = 0) (g : D.gap p i j = 0) :
    Clean (D.edge d i j) (2*D.b.factorization p.val) := by
  apply Clean.cancel _ (hd.unitOther hp h ij zero)
  have b := cleanNat (p:=p.val) D.pos.ne'
  have diff := cleanOf (unitInt (p:=p.val) (D.sep_ne ij) g)
  rw [hd.prod,sq,two_mul]
  simpa using (b.mul b).mul diff

/-- A nonzero cost at a prime away from b and the four pivot differences
is at least one. There is no integrality assertion for arbitrary extensions. -/
lemma Roots.evCases (hd : D.Roots d) (hp : p.val ≠ 2) (h : ∀ i, D.r p i = 0)
    (eb : D.e p = 0) (ij : i ≠ j) : D.ev d i j = 0 ∨ 1 ≤ D.ev d i j := by
  have a := hd.ev0 ij
  have b := hd.mv0 ij
  have er := valMinEither (hd.termNe i j) (hd.termNe j i) (hd.m_ne ij) (hd.e_ne ij)
  rw [hd.valTerm,hd.valTerm,h i,h j,dy,ite_eq_right hp,zero_div,add_zero,add_zero,add_zero] at er
  change min (D.mv d i j) (D.ev d i j) ≤ min _ _ at er
  have low := valMinSub (hd.termNe i j) (hd.termNe j i) (hd.e_ne ij)
  rw [hd.valTerm,hd.valTerm,h i,h j,zero_div,add_zero,add_zero] at low
  change min _ _ ≤ D.ev d i j at low
  rcases le_or_gt 1 (min (ordN p.val (D.x i)) (ordN p.val (D.x j))) with u|u
  · exact .inr (u.trans low)
  have z : min (ordN p.val (D.x i)) (ordN p.val (D.x j)) ≤ 0 := by
    rcases min_lt_iff.mp u with v|v
    · exact min_le_of_left_le ((ordN_cases _ _).resolve_right (not_le.mpr v)).le
    exact min_le_of_right_le ((ordN_cases _ _).resolve_right (not_le.mpr v)).le
  rcases min_le_iff.mp (er.trans z) with v|v
  · have sum := hd.prodVal ij
    have eq : D.ev d i j = D.gap p i j := by linarith
    rw [eq]
    exact ordZ_cases ..
  exact .inl (le_antisymm v a)

end Data
end RudinPivot
