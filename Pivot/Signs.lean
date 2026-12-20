module

public import Pivot.Align

@[expose] public section
set_option autoImplicit false

noncomputable section
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Beal.Cyclic.Fiber
open Real
open scoped Classical
namespace RudinPivot


def kind (a b c d : Bool) : Bool := (a == b) && (c == d) && !(a == c)

def splitWord (s : Sign) : Bool := kind (s 0) (s 1) (s 2) (s 3) ||
    kind (s 0) (s 2) (s 1) (s 3) || kind (s 0) (s 3) (s 1) (s 2)

def splitWt (s : Sign) : ℝ := if splitWord s then 1 else 0

def mark (s : Sign) (i j : Idx) : ℕ := if s i = s j then 1 else 0

lemma homogeneous (s : Sign) (h : splitWord s = false) :
    mark s 0 1 + mark s 2 3 = mark s 0 2 + mark s 1 3 ∧
    mark s 0 1 + mark s 2 3 = mark s 0 3 + mark s 1 2 := by
  unfold splitWord kind at h
  unfold mark
  revert h
  generalize s 0 = a; generalize s 1 = b; generalize s 2 = c; generalize s 3 = d
  cases a <;> cases b <;> cases c <;> cases d <;> decide

lemma kind_spec {a b c d : Bool} (h : kind a b c d = true) :
    a=b ∧ c=d ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d := by
  revert h
  cases a <;> cases b <;> cases c <;> cases d <;> decide

def wordEquiv : (Bool × Bool × Bool × Bool) ≃ Sign where
  toFun t := ![t.1,t.2.1,t.2.2.1,t.2.2.2]
  invFun s := (s 0,s 1,s 2,s 3)
  left_inv _ := rfl
  right_inv s := by
    funext i
    obtain rfl|rfl|rfl|rfl : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := idxCases i
    all_goals rfl

lemma splitMean : ∑ s : Sign, splitWt s = 6 := by
  let w : Sign → ℕ := fun s => if splitWord s then 1 else 0
  have eq : ∑ s, w s = 6 := by
    rw [← Equiv.sum_comp wordEquiv w]
    simp only [Fintype.sum_prod_type,Fintype.sum_bool]
    unfold w
    decide
  have f : splitWt = fun s => (w s:ℝ) := by
    funext s
    unfold w splitWt
    split <;> norm_num
  rw [f,← Nat.cast_sum,eq]
  norm_num

def oneFlip (i : Idx) : Equiv.Perm Sign := twist (fun j => decide (j=i))

lemma flip_i (s : Sign) (i : Idx) : oneFlip i s i = !(s i) := by
  simp [oneFlip,twist]
lemma flip_j (s : Sign) {i j : Idx} (ij : i ≠ j) : oneFlip i s j = s j := by
  simp [oneFlip,twist,ij.symm]

lemma halfMean {f : Sign → ℝ} {x : ℝ} (i : Idx)
    (h : ∀ s, f s + f (oneFlip i s) = x) : ∑ s, f s = 8*x := by
  have eq := Finset.sum_congr (rfl : (Finset.univ : Finset Sign) = Finset.univ)
    (fun s _ => h s)
  rw [Finset.sum_add_distrib,Equiv.sum_comp,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,signCard] at eq
  push_cast at eq
  linarith

lemma sixMean {f : Sign → Idx → Idx → ℝ} {g : Idx → Idx → ℝ}
    (h : ∀ i j, i ≠ j → ∑ s, f s i j = 8 * g i j) :
    ∑ s, sixSum (f s) = 8 * sixSum g := by
  simp only [sixSum,Finset.sum_add_distrib,h 0 1 (by decide),h 2 3 (by decide),
    h 0 2 (by decide),h 1 3 (by decide),h 0 3 (by decide),h 1 2 (by decide)]
  ring

lemma sixCases {f : Idx → Idx → ℝ} (h : ∀ i j, i ≠ j → f i j = 0 ∨ 1 ≤ f i j) :
    ((f 0 1 = 0 ∧ f 2 3 = 0) ∧ (f 0 2 = 0 ∧ f 1 3 = 0) ∧
      (f 0 3 = 0 ∧ f 1 2 = 0)) ∨ 1 ≤ sixSum f := by
  have merge {x y : ℝ} {A B : Prop}
      (hx : (A ∧ x = 0) ∨ 1 ≤ x) (hy : (B ∧ y = 0) ∨ 1 ≤ y) :
      ((A ∧ B) ∧ x+y=0) ∨ 1 ≤ x+y := by
    rcases hx with ⟨a,ha⟩|ha <;> rcases hy with ⟨b,hb⟩|hb
    · exact .inl ⟨⟨a,b⟩,by linarith⟩
    all_goals exact .inr (by linarith)
  have step (i j : Idx) (e : i ≠ j) : (f i j=0 ∧ f i j=0) ∨ 1 ≤ f i j :=
    (h i j e).imp_left fun t => ⟨t,t⟩
  have z := merge
    (merge (step 0 1 (by decide)) (step 2 3 (by decide)))
    (merge (merge (step 0 2 (by decide)) (step 1 3 (by decide)))
      (merge (step 0 3 (by decide)) (step 1 2 (by decide))))
  exact z.imp And.left (fun w => by unfold sixSum; linarith)

namespace Data
variable {q L : ℕ} {D : Data q L} {p : Nat.Primes} {d : Idx → Ext p}

def likeGap (D : Data q L) (p : Nat.Primes) (s : Sign) (i j : Idx) :=
  if s i = s j then D.gap p i j else 0

lemma likeMean (D : Data q L) (p : Nat.Primes) :
    ∑ s, sixSum (D.likeGap p s) = 8 * D.G p := by
  apply sixMean
  intro i j ij
  apply halfMean i
  intro s
  unfold likeGap
  rw [flip_i,flip_j s ij]
  cases s i <;> cases s j <;> simp

lemma Roots.evMean (hd : D.Roots d) (eb : D.e p = 0) :
    ∑ s, sixSum (D.ev (flip d s)) = 8 * D.G p := by
  apply sixMean
  intro i j ij
  apply halfMean i
  intro s
  have h : D.edge (flip d (oneFlip i s)) i j = D.mate (flip d s) i j := by
    unfold edge mate flip
    rw [flip_i,flip_j s ij]
    cases s i <;> simp [sub_eq_add_neg]
  have v := (hd.flipped s).prodVal ij
  rw [eb,mul_zero,zero_add] at v
  unfold ev
  rw [h]
  exact v

lemma Aligned.width (hd : D.Roots d) (ha : D.Aligned d) (s : Sign) :
    splitWt s * (4 * D.e p - D.R p) ≤ D.w (flip d s) := by
  have h := hd.flipped s
  by_cases w : splitWord s = true
  swap
  · rw [splitWt,ite_eq_right w,zero_mul]
    exact width_nn ..
  rw [splitWt,ite_eq_left w,one_mul]
  have like (i j : Idx) (ij : i ≠ j) (eq : s i = s j) :
      2 * D.e p - (D.r p i + D.r p j)/2 ≤ D.ev (flip d s) i j := by
    have e := h.prodVal ij
    rw [ha.same s eq] at e
    linarith only [e,D.gnn p i j]
  have opp := fun {i j : Idx} (ne : s i ≠ s j) => ha.opp s ne
  have low0 (x y z : ℝ) : low x y z ≤ x := min_le_left ..
  have low1 (x y z : ℝ) : low x y z ≤ y := (min_le_right ..).trans (min_le_left ..)
  unfold Data.w spread RudinPivot.width R fourSum
  rw [h.uv,h.vv,h.tv]
  generalize ht : low _ _ _ = b
  have f := ht.ge.trans (low0 ..)
  have g := ht.ge.trans (low1 ..)
  simp only [splitWord,Bool.or_eq_true] at w
  rcases w with (w|w)|w
  · obtain ⟨a,b,c,d,e,f⟩ := kind_spec w
    linarith only [like _ _ (by decide) a,like _ _ (by decide) b,
      opp c,opp d,opp e,opp f,g]
  · obtain ⟨a,b,c,d,e,j⟩ := kind_spec w
    linarith only [like _ _ (by decide) a,like _ _ (by decide) b,
      opp c,opp d,opp e.symm,opp j,f]
  · obtain ⟨a,b,c,d,e,j⟩ := kind_spec w
    linarith only [like _ _ (by decide) a,like _ _ (by decide) b,
      opp c,opp d,opp e.symm,opp j.symm,f]

end Data
end RudinPivot
