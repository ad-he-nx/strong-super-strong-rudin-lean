module

public import Pivot.Signs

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

def Earn (D : Data q L) (d : Idx → Ext p) (g : ℝ) : Prop :=
  ∃ f : Sign → ℝ, (∀ s, D.Score (flip d s) (f s)) ∧ 16*g ≤ ∑ s, f s

lemma Earn.const {a : ℝ} (h : ∀ s, D.Score (flip d s) a) : D.Earn d a := by
  refine ⟨fun _ => a, h,?_⟩
  simp

lemma Earn.change {a : ℝ} {t : Sign} (h : D.Earn (flip d t) a) : D.Earn d a := by
  obtain ⟨f,b,c⟩ := h
  refine ⟨fun s => f ((twist t).symm s), ?_, ?_⟩
  · intro s
    simpa only [flip_flip,Equiv.apply_symm_apply] using b ((twist t).symm s)
  rwa [Equiv.sum_comp]

lemma Roots.lowOdd (hd : D.Roots d) (hp : p.val ≠ 2)
    (le : 2*D.e p ≤ D.R p) (bad : 1 ≤ D.R p) : D.Earn d (D.Bterm p) := by
  apply Earn.const
  intro s
  apply ((hd.flipped s).charged hp).mono
  have w : 0 ≤ D.w (flip d s) := width_nn ..
  unfold Bterm
  linarith only [le,bad,w,D.Gnn p]

lemma Aligned.bad (hd : D.Roots d) (ha : D.Aligned d) (hp : p.val ≠ 2)
    (bad : 1 ≤ D.R p) : D.Earn d (D.Bterm p) := by
  refine ⟨fun s => 0.01546 * (splitWt s * (4 * D.e p - D.R p)) - 1, fun s => ?_, ?_⟩
  · exact ((hd.flipped s).charged hp).mono (by linarith only [ha.width hd s])
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.sum_mul,splitMean,
    Finset.sum_const,Finset.card_univ,signCard,nsmul_eq_mul]
  push_cast
  unfold Bterm
  linarith only [bad,D.Rnn p,D.Gnn p]

lemma Roots.unramified (hd : D.Roots d) (hp : p.val ≠ 2)
    (h : ∀ i, D.r p i = 0) (eb : D.e p = 0) :
    D.Score d (-sixSum (D.ev d)) := by
  rcases sixCases (fun i j ij => hd.evCases hp h eb ij) with
    ⟨⟨a,b⟩,⟨c,f⟩,g,k⟩ | bound
  · have E (i j : Idx) (ij : i ≠ j) (z : D.ev d i j = 0) :=
      hd.unitEdge hp h ij z
    have x :=
      (E 0 1 (by decide) a).mul (E 2 3 (by decide) b)
    have y :=
      ((E 0 2 (by decide) c).mul (E 1 3 (by decide) f)).neg
    have z :=
      (E 0 3 (by decide) g).mul (E 1 2 (by decide) k)
    apply (seenClean hp x y z).mono
    exact neg_nonpos.mpr (sixSum_nn fun _ _ ij => hd.ev0 ij)
  exact (hd.charged hp).mono (by linarith [show 0 ≤ D.w d from width_nn ..])

lemma Roots.zeroOdd (hd : D.Roots d) (hp : p.val ≠ 2)
    (h : ∀ i, D.r p i = 0) (eb : D.e p = 0) : D.Earn d (D.Bterm p) := by
  refine ⟨fun s => -sixSum (D.ev (flip d s)),fun s => (hd.flipped s).unramified hp h eb,?_⟩
  rw [Finset.sum_neg_distrib, hd.evMean eb, Bterm, eb]
  linarith [D.Rnn p]

lemma Aligned.clean (hd : D.Roots d) (ha : D.Aligned d) (hp : p.val ≠ 2)
    (h : ∀ i, D.r p i = 0) (s : Sign) {i j : Idx} (ij : i ≠ j)
    (g : D.likeGap p s i j = 0) :
    Clean (D.edge (flip d s) i j) (mark s i j * (2 * D.b.factorization p.val)) := by
  by_cases e : s i = s j
  · rw [mark,ite_eq_left e,one_mul]
    apply (hd.flipped s).cleanLike hp h ij
    · rw [ha.same s e, h i,h j]
      norm_num
    rwa [likeGap,ite_eq_left e] at g
  rw [mark,ite_eq_right e,zero_mul]
  apply (hd.flipped s).unitEdge hp h ij
  rw [ha.opp s e,h i,h j]
  norm_num

lemma Aligned.score (hd : D.Roots d) (ha : D.Aligned d) (hp : p.val ≠ 2)
    (h : ∀ i, D.r p i = 0) (big : 1 ≤ D.e p) (s : Sign) :
    D.Score (flip d s) (0.01546*(splitWt s * (4 * D.e p - D.R p)) -
      sixSum (D.likeGap p s)) := by
  have alt (i j : Idx) (_ : i ≠ j) :
      D.likeGap p s i j = 0 ∨ 1 ≤ D.likeGap p s i j := by
    unfold likeGap
    split
    · exact ordZ_cases ..
    exact .inl rfl
  have nn : 0 ≤ sixSum (D.likeGap p s) := by
    apply sixSum_nn
    intro i j ij
    rcases alt i j ij with v|v <;> linarith
  have b := ha.width hd s
  rcases sixCases alt with ⟨⟨a,c⟩,⟨f,g⟩,j,k⟩|u
  · cases hs : splitWord s
    · have C (i j : Idx) (ij : i ≠ j) (z : D.likeGap p s i j = 0) := ha.clean hd hp h s ij z
      obtain ⟨l,m⟩ := homogeneous s hs
      have x := (C 0 1 (by decide) a).mul (C 2 3 (by decide) c)
      have y := ((C 0 2 (by decide) f).mul (C 1 3 (by decide) g)).neg
      have z := (C 0 3 (by decide) j).mul (C 1 2 (by decide) k)
      rw [← add_mul] at x
      rw [← add_mul,← l] at y
      rw [← add_mul,← m] at z
      apply (seenClean hp x y z).mono
      simp only [splitWt,hs,Bool.false_eq_true,ite_false,zero_mul,mul_zero,zero_sub]
      exact neg_nonpos.mpr nn
    · have eq : D.R p = 0 := by simp [R,fourSum,h]
      have w : 4 ≤ D.w (flip d s) := by
        rw [splitWt,ite_eq_left hs,one_mul,eq,sub_zero] at b
        linarith only [b,big]
      exact ((hd.flipped s).deep hp w).mono (by linarith only [nn,b])
  exact ((hd.flipped s).charged hp).mono (by linarith only [u,b])

lemma Aligned.good (hd : D.Roots d) (ha : D.Aligned d) (hp : p.val ≠ 2)
    (h : ∀ i, D.r p i = 0) (big : 1 ≤ D.e p) :
    D.Earn d (D.Bterm p) := by
  refine ⟨_,fun s => ha.score hd hp h big s,?_⟩
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.sum_mul,splitMean,
    likeMean, Bterm]
  linarith only [D.Rnn p]

theorem Roots.odd (hd : D.Roots d) (hp : p.val ≠ 2) : D.Earn d (D.Bterm p) := by
  by_cases hot : D.R p < 2*D.e p
  · obtain ⟨s,hs⟩ := hd.align hp hot
    apply Earn.change (t:=s)
    rcases fourSum_cases (v:=D.r p) (fun _ => ordZ_cases ..) with h|h
    · apply hs.good (hd.flipped s) hp h
      rcases (show D.e p = 0 ∨ 1 ≤ D.e p from ordN_cases ..) with eb|eb
      · linarith only [eb,hot,D.Rnn p]
      exact eb
    exact hs.bad (hd.flipped s) hp h
  rcases fourSum_cases (v:=D.r p) (fun _ => ordZ_cases ..) with h|h
  · have e : D.R p = 0 := by simp [R,fourSum,h]
    exact hd.zeroOdd hp h (by linarith [D.enn p])
  exact hd.lowOdd hp (le_of_not_gt hot) h

end Data
end RudinPivot
