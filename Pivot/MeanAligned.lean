module

public import Pivot.MeanUnaligned

@[expose] public section

/-! The sharp odd-prime mean. For a ramified pivot, alignment determines
the orders of all four differences modulo two. -/
set_option autoImplicit false
noncomputable section
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Beal.Cyclic.Fiber
open Real RudinPivot
open scoped Classical
namespace RudinMean

variable {q L : ℕ} {D : Data q L} {p : Nat.Primes} {d : Idx → Ext p}

lemma aligned_zero (hd : D.Roots d) (hp : p.val ≠ 2)
    (ha : D.Aligned d) (small : D.R p < 2) (i : Idx) : D.r p i = 0 := by
  have h := ha i i
  have u : D.mate d i i = (2:Ext p)*((D.x i:Ext p)*d i) := by
    unfold Data.mate
    ring
  rw [Data.mv,u,valMul two_ne_zero (hd.termNe i i),(valTwo (p:=p.val)).padVal,
    dy,ite_eq_right hp,hd.valTerm] at h
  rcases ordN_cases p.val (D.x i) with t|t
  · linarith
  linarith only [t,h,D.rLe p i,small]

lemma aligned_cost (hd : D.Roots d) (ha : D.Aligned d)
    (h : ∀ i, D.r p i = 0) (s : Sign) (i j : Idx) (ij : i ≠ j) :
    D.ev (flip d s) i j =
      D.likeGap p s i j + (mark s i j : ℝ) * (2 * D.e p) := by
  by_cases eq : s i = s j
  · have p₁ := (hd.flipped s).prodVal ij
    rw [ha.same s eq,h i,h j] at p₁
    simp only [Data.likeGap,mark,ite_eq_left eq,Nat.cast_one]
    linarith
  rw [ha.opp s eq,h i,h j,Data.likeGap,ite_eq_right eq,mark,ite_eq_right eq]
  norm_num

lemma aligned_gap (hd : D.Roots d) (hp : p.val ≠ 2) (ha : D.Aligned d)
    (h : ∀ i, D.r p i = 0) (s : Sign) (hs : splitWord s = false)
    (pos : 1 ≤ sixSum (D.likeGap p s)) :
    D.Score (flip d s) (-(2/3)*sixSum (D.likeGap p s)) := by
  have alt (i j : Idx) (_ : i ≠ j) : shortOrZero (D.likeGap p s i j) := by
    unfold Data.likeGap
    split
    · exact ordZ_cases ..
    exact Or.inl rfl
  have f := aligned_cost hd ha h s
  have t := hd.flipped s
  obtain ⟨l,m⟩ := homogeneous s hs
  refine extra_edges t hp (t:=((mark s 0 1 + mark s 2 3 : ℕ) : ℝ)*(2*D.e p)) alt
    ?_ ?_ ?_ pos
  · rw [t.uv,f 0 1 (by decide),f 2 3 (by decide),Nat.cast_add]; ring
  · rw [t.vv,f 0 2 (by decide),f 1 3 (by decide),l,Nat.cast_add]; ring
  rw [t.tv,f 0 3 (by decide),f 1 2 (by decide),m,Nat.cast_add]; ring

lemma aligned_score (hd : D.Roots d) (hp : p.val ≠ 2) (ha : D.Aligned d)
    (h : ∀ i, D.r p i = 0) (big : 1 ≤ D.e p) (s : Sign) :
    D.Score (flip d s) (0.01546*(splitWt s * (4 * D.e p - D.R p)) -
      (2/3)*sixSum (D.likeGap p s)) ∧
    0.01546*(splitWt s * (4 * D.e p - D.R p)) - (2/3)*sixSum (D.likeGap p s) ≤
      0.01546*D.w (flip d s) := by
  have alt (i j : Idx) (_ : i ≠ j) :
      D.likeGap p s i j = 0 ∨ 1 ≤ D.likeGap p s i j := by
    unfold Data.likeGap
    split
    · exact ordZ_cases ..
    exact Or.inl rfl
  have nn : 0 ≤ sixSum (D.likeGap p s) := sixSum_nn fun i j ij =>
    shortOrZero.nn (alt i j ij)
  have b := ha.width hd s
  refine ⟨?_,by linarith only [b,nn]⟩
  cases hs : splitWord s
  · rcases sixCases alt with ⟨⟨a,c⟩,⟨f,g⟩,j,k⟩|u
    · have zero : sixSum (D.likeGap p s) = 0 := by rw [sixSum,a,c,f,g,j,k]; ring
      exact (ha.score hd hp h big s).mono (by rw [zero]; linarith)
    exact (aligned_gap hd hp ha h s hs u).mono
      (by simp only [splitWt,hs,Bool.false_eq_true,ite_false]; linarith)
  have zero : D.R p = 0 := by simp [Data.R,fourSum,h]
  have w : 4 ≤ D.w (flip d s) := by
    rw [splitWt,ite_eq_left hs,one_mul,zero,sub_zero] at b
    linarith only [b,big]
  exact ((hd.flipped s).deep hp w).mono (by linarith only [b,nn])

lemma aligned (hd : D.Roots d) (hp : p.val ≠ 2) (ha : D.Aligned d)
    (big : 1 ≤ D.e p) : Covers D d := by
  rcases le_or_gt 2 (D.R p) with bad | small
  · refine ⟨fun s => 0.01546 * (splitWt s * (4 * D.e p - D.R p)) - 1, fun s => ?_, ?_⟩
    · exact ⟨((hd.flipped s).charged hp).mono (by linarith only [ha.width hd s]),
        by linarith only [ha.width hd s]⟩
    rw [Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.sum_mul,splitMean,
      Finset.sum_const,Finset.card_univ,signCard,nsmul_eq_mul,g,ite_eq_right hp,α]
    push_cast
    linarith only [bad,D.Gnn p]
  refine ⟨_,aligned_score hd hp ha (aligned_zero hd hp ha small) big,?_⟩
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.sum_mul,splitMean,
    ← Finset.mul_sum,Data.likeMean,g,ite_eq_right hp,α]
  linarith only [D.Rnn p]

lemma odd_prime (hd : D.Roots d) (hp : p.val ≠ 2) : Covers D d := by
  by_cases hot : D.R p < 2 * D.e p
  · obtain ⟨s,hs⟩ := hd.align hp hot
    apply Covers.change (s:=s)
    apply aligned (hd.flipped s) hp hs
    rcases (show D.e p = 0 ∨ 1 ≤ D.e p from ordN_cases ..) with eb|eb
    · linarith only [eb,hot,D.Rnn p]
    exact eb
  push Not at hot
  rcases le_or_gt 2 (D.R p) with bad | small
  · have le : g D p ≤ -1 := by
      rw [g,ite_eq_right hp,α]
      linarith only [bad,hot,D.Gnn p]
    apply Covers.flat _ (by linarith only [le])
    intro s
    exact ((hd.flipped s).charged hp).mono
      (by linarith only [le,show 0 ≤ D.w (flip d s) from width_nn ..])
  apply unaligned hd hp _ small
  rcases (show D.e p = 0 ∨ 1 ≤ D.e p from ordN_cases ..) with t|t
  · exact t
  linarith only [small,hot,t]

end RudinMean
