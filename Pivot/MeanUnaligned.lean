module

public import Pivot.MeanGap

@[expose] public section

/-! Odd prime, pivot a unit and total order of the four differences
below two. The radical at any ramified index costs half a unit in
absolute derivative order. A nonzero edge order still costs at least one. -/
set_option autoImplicit false
noncomputable section
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Beal.Cyclic.Fiber
open Real RudinPivot
open scoped Classical
namespace RudinMean

variable {q L : ℕ} {D : Data q L} {p : Nat.Primes} {d : Idx → Ext p}
variable {i j : Idx}

lemma two_in_R (D : Data q L) (p : Nat.Primes) (ij : i ≠ j) :
    D.r p i + D.r p j ≤ D.R p := by
  unfold Data.R fourSum
  rcases idxCases i with rfl|rfl|rfl|rfl <;> rcases idxCases j with rfl|rfl|rfl|rfl
  all_goals first
    | exact False.elim (ij rfl)
    | linarith only [D.rnn p 0,D.rnn p 1,D.rnn p 2,D.rnn p 3]

lemma mixed_gap (ij : i ≠ j) (h : D.r p i ≠ D.r p j) (small : D.R p < 2) :
    D.gap p i j = 0 := by
  have step : VExact p.val ((D.D j:Ext p) - (D.D i:Ext p))
      (min (D.r p j) (D.r p i)) :=
    (valInt (D.nz j)).sub_of_ne (valInt (D.nz i)) h.symm
  rw [← Int.cast_sub] at step
  have e : D.gap p i j = min (D.r p j) (D.r p i) := (valInt (D.sep_ne ij)).unique step
  rw [e]
  rcases (show D.r p j = 0 ∨ 1 ≤ D.r p j from ordZ_cases ..) with a|a
  · exact (min_eq_left (a.le.trans (D.rnn p i))).trans a
  rcases (show D.r p i = 0 ∨ 1 ≤ D.r p i from ordZ_cases ..) with b|b
  · exact (min_eq_right (b.le.trans (D.rnn p j))).trans b
  linarith only [a,b,two_in_R D p ij,small]

lemma gap_cases (hd : D.Roots d) (hp : p.val ≠ 2) (eb : D.e p = 0)
    (small : D.R p < 2) (ij : i ≠ j) : shortOrZero (D.ev d i j) := by
  have a := hd.ev0 ij
  have b := hd.mv0 ij
  by_cases h : D.r p i = D.r p j
  swap
  · exact Or.inl (by linarith only [a,b,eb,hd.prodVal ij,mixed_gap ij h small])
  have zi : D.r p i = 0 := by
    rcases (show D.r p i = 0 ∨ 1 ≤ D.r p i from ordZ_cases ..) with t|t
    · exact t
    linarith only [h,t,small,two_in_R D p ij]
  have zj := h.symm.trans zi
  have er := valMinEither (hd.termNe i j) (hd.termNe j i) (hd.m_ne ij) (hd.e_ne ij)
  rw [hd.valTerm,hd.valTerm,zi,zj,dy,ite_eq_right hp,zero_div,add_zero,add_zero,add_zero] at er
  change min (D.mv d i j) (D.ev d i j) ≤ min _ _ at er
  have low := valMinSub (hd.termNe i j) (hd.termNe j i) (hd.e_ne ij)
  rw [hd.valTerm,hd.valTerm,zi,zj,zero_div,add_zero,add_zero] at low
  change min _ _ ≤ D.ev d i j at low
  rcases le_or_gt 1 (min (ordN p.val (D.x i)) (ordN p.val (D.x j))) with u|u
  · exact Or.inr (u.trans low)
  have z : min (ordN p.val (D.x i)) (ordN p.val (D.x j)) ≤ 0 := by
    rcases min_lt_iff.mp u with v|v
    · exact min_le_of_left_le ((ordN_cases _ _).resolve_right (not_le.mpr v)).le
    exact min_le_of_right_le ((ordN_cases _ _).resolve_right (not_le.mpr v)).le
  rcases min_le_iff.mp (er.trans z) with v|v
  · have eq : D.ev d i j = D.gap p i j := by linarith only [b,v,eb,hd.prodVal ij]
    rw [eq]
    exact ordZ_cases ..
  exact Or.inl (le_antisymm v a)

lemma absolute_radical (hd : D.Roots d) (hp : p.val ≠ 2) (i : Idx) :
    JBound (d i) 0 (-(D.R p/2)) := by
  rcases (show D.r p i = 0 ∨ 1 ≤ D.r p i from ordZ_cases ..) with t|t
  · have u := unitInt (p:=p.val) (D.nz i) t
    rw [← hd i] at u
    have v := ((lossAtZero u).rootOdd hp).unit (by rw [hd.valRad,t]; norm_num)
    exact v.bound.mono le_rfl (by linarith only [D.Rnn p])
  have u : Loss (d i) 1 := by simpa [dy,hp] using hd.radLoss i
  apply u.jet.bound.mono
  · rw [hd.valRad]; linarith
  rw [hd.valRad]
  linarith only [t,D.rLe p i]

lemma half_edge (hd : D.Roots d) (hp : p.val ≠ 2)
    (ij : i ≠ j) (zero : D.ev d i j = 0) :
    Loss (D.edge d i j) (D.R p/2) := by
  have f (a b : Idx) : JBound ((D.x a:Ext p) * d b) 0 (-(D.R p/2)) := by
    apply ((JBound.natCast (D.x a)).mul (absolute_radical hd hp b)).mono
    · simp
    apply le_min <;> linarith only [D.Rnn p]
  have e : JBound (D.edge d i j) 0 (-(D.R p/2)) := by
    simpa [Data.edge] using (f i j).sub_min (f j i)
  refine ⟨?_⟩
  rw [show padVal (D.edge d i j) = 0 from zero,zero_sub]
  have v := vExact_padVal (hd.e_ne ij)
  rw [show padVal (D.edge d i j) = 0 from zero] at v
  exact e.exact v

lemma unaligned_score (hd : D.Roots d) (hp : p.val ≠ 2)
    (eb : D.e p = 0) (small : D.R p < 2) :
    D.Score d (-(D.R p/2) - (2/3)*sixSum (D.ev d)) := by
  have alt := fun (i j : Idx) (ij : i ≠ j) => gap_cases hd hp eb small ij
  rcases sixCases alt with ⟨⟨a,b⟩,⟨c,f⟩,k,l⟩|pos
  · have x := (half_edge hd hp (by decide : (0:Idx) ≠ 1) a).mul
      (half_edge hd hp (by decide : (2:Idx) ≠ 3) b)
    have y := ((half_edge hd hp (by decide : (0:Idx) ≠ 2) c).mul
      (half_edge hd hp (by decide : (1:Idx) ≠ 3) f)).neg
    have z := (half_edge hd hp (by decide : (0:Idx) ≠ 3) k).mul
      (half_edge hd hp (by decide : (1:Idx) ≠ 2) l)
    have test {u v : Ext p} (hu : Loss u (D.R p/2)) (hv : Loss v (D.R p/2)) :
        LocalTest p u v (-(D.R p/2)) :=
      localSame hp (hu.div hv.neg) (by linarith [D.Rnn p]) (by linarith [D.Rnn p])
        (by linarith [abs_nonneg (padVal (u / -v))])
    have w : D.w d = 0 := by
      unfold Data.w spread width low
      rw [hd.uv,hd.vv,hd.tv,a,b,c,f,k,l]
      norm_num
    refine ⟨_,_,_,test x y,test y z,test z x,?_⟩
    unfold Data.w at w
    rw [w,sixSum,a,b,c,f,k,l]
    linarith
  exact (extra_edges hd hp (t:=0) alt (by rw [hd.uv,add_zero])
    (by rw [hd.vv,add_zero]) (by rw [hd.tv,add_zero]) pos).mono
    (by linarith only [D.Rnn p])

lemma unaligned (hd : D.Roots d) (hp : p.val ≠ 2)
    (eb : D.e p = 0) (small : D.R p < 2) : Covers D d := by
  refine ⟨_,fun s => ⟨unaligned_score (hd.flipped s) hp eb small,?_⟩,?_⟩
  · have h : 0 ≤ sixSum (D.ev (flip d s)) := sixSum_nn fun _ _ ij => (hd.flipped s).ev0 ij
    linarith only [h,D.Rnn p,show 0 ≤ D.w (flip d s) from width_nn ..]
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,hd.evMean eb,Finset.sum_const,
    Finset.card_univ,signCard,nsmul_eq_mul,g,ite_eq_right hp,α,eb]
  push_cast
  linarith only [D.Rnn p]

end RudinMean
