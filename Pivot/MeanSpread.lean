module

public import Pivot.MeanDefs

@[expose] public section

/-! Recover the contribution of the equal-order pair at a moderate spread.
The same counting lemma deals with the dyadic ceiling on inactive slots. -/
set_option autoImplicit false
noncomputable section
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Beal.Cyclic.Fiber
open Real RudinPivot
open scoped Classical
namespace RudinMean

variable {p : Nat.Primes} {x y z : Ext p} {a b c w : ℝ}

/-- The exceptional coordinate pays a and the other two pay b. -/
def pairPay (p : Nat.Primes) (x y z : Ext p) (w a b : ℝ) : Prop :=
  ∃ u, LocalTest p x y u ∧
    w * (u-b) = (padVal z - low (padVal x) (padVal y) (padVal z)) * (a-b)

lemma pair_join (hw : 0 < spread p x y z)
    (i : pairPay p x y z (spread p x y z) a b)
    (j : pairPay p y z x (spread p x y z) a b)
    (k : pairPay p z x y (spread p x y z) a b)
    (le : 3 * (c + spread p x y z / 6) ≤ a + 2*b) :
    Seen p x y z c := by
  obtain ⟨u,hu,eu⟩ := i
  obtain ⟨v,hv,ev⟩ := j
  obtain ⟨r,hr,er⟩ := k
  rw [rotateLow (padVal y) (padVal z) (padVal x),
    rotateLow (padVal x) (padVal y) (padVal z)] at er
  rw [rotateLow (padVal x) (padVal y) (padVal z)] at ev
  refine ⟨u,v,r,hu,hv,hr,le.trans ?_⟩
  apply le_of_mul_le_mul_left _ hw
  have eq : (padVal z - low (padVal x) (padVal y) (padVal z)) +
      (padVal x - low (padVal x) (padVal y) (padVal z)) +
      (padVal y - low (padVal x) (padVal y) (padVal z)) = spread p x y z := by
    unfold spread width
    ring
  linarith only [eu,ev,er,congrArg (fun v : ℝ => v * (a-b)) eq]

lemma pay_odd (hp : p.val ≠ 2)
    (hx : Loss x 1) (hy : Loss y 1) (hz : Loss z 1) (h : x+y+z=0)
    (eq : spread p x y z = w) (lo : 1 ≤ w) (hi : w ≤ 4) :
    pairPay p x y z w 0 (-1+w/4) := by
  rcases triSplit hx.ne hy.ne hz.ne h with ⟨same,e⟩ | ⟨op,e⟩
  · refine ⟨0,?_,by rw [e,eq]⟩
    have t := diffAtHigh hx hy hz h same
    rw [eq] at t
    have u : JExact (x / -y) 0 0 := by
      have v := (JExact.one (p:=p)).add_of_lt t.bound (by linarith)
      rw [show (1:Ext p)+(x / -y - 1)=x / -y by ring] at v
      exact v.mono (le_min le_rfl (by linarith))
    apply localSame hp (lossAtZero u) le_rfl le_rfl
    rw [u.padVal]
    norm_num
  refine ⟨-1+w/4,?_,by rw [e,sub_self,mul_zero,zero_mul]⟩
  apply localSame hp (hx.div hy.neg) zero_le_one (by linarith)
  rw [valDiv hx.ne hy.neg.ne,valNeg hy.ne,op,eq]

lemma moderate (hp : p.val ≠ 2)
    (hx : Loss x 1) (hy : Loss y 1) (hz : Loss z 1) (h : x+y+z=0)
    (lo : 1 ≤ spread p x y z) : Seen p x y z (-2/3) := by
  rcases le_total 4 (spread p x y z) with hi|hi
  · exact (seenDeep hp hx hy hz h hi).mono (by linarith)
  exact pair_join (by linarith)
    (pay_odd hp hx hy hz h rfl lo hi)
    (pay_odd hp hy hz hx (rotateSum h) (rotateWidth ..) lo hi)
    (pay_odd hp hz hx hy (rotateSum (rotateSum h))
      ((rotateWidth ..).trans (rotateWidth ..)) lo hi) (by linarith)

lemma two_test (hp : p.val = 2) (hx : Loss x 2) (hy : Loss y 2)
    (h1 : a ≤ -1) (h2 : a ≤ -3 + |padVal x-padVal y|/4) :
    LocalTest p x y a := by
  intro r hr
  have step (s : Ext p) (hs : s^2 = x / -y) : Shape.square.Local p four.q s a := by
    have e := hx.div hy.neg
    have h : Loss (s^2) 2 := by rw [hs]; exact e
    have d : Loss s 3 := h.root.mono (by norm_num [dy,hp])
    refine .inactive d.jet (by norm_num) ?_
    rw [valRoot hs e.ne,valDiv hx.ne hy.neg.ne,valNeg hy.ne,
      abs_div,abs_of_pos (show (0:ℝ)<2 by norm_num)]
    apply le_min
    · norm_num [Shape.vd,Shape.n,Shape.wild,hp]
      linarith
    norm_num [Shape.vd,Shape.n,Shape.wild,hp]
    linarith
  exact ⟨a,a,step r hr,step (-r) (by simpa using hr),by linarith⟩

lemma pay_two (hp : p.val = 2)
    (hx : Loss x 2) (hy : Loss y 2) (hz : Loss z 2) (h : x+y+z=0)
    (eq : spread p x y z = w) :
    pairPay p x y z w (-3) (min (-1) (-3+w/4)) := by
  rcases triSplit hx.ne hy.ne hz.ne h with ⟨same,e⟩ | ⟨op,e⟩
  · refine ⟨-3,two_test hp hx hy (by norm_num) ?_,by rw [e,eq]⟩
    rw [same,sub_self,abs_zero]
    norm_num
  refine ⟨min (-1) (-3+w/4),two_test hp hx hy (min_le_left ..) ?_,by rw [e,sub_self,mul_zero,zero_mul]⟩
  rw [op,eq]
  exact min_le_right ..

lemma dyadic (hp : p.val = 2)
    (hx : Loss x 2) (hy : Loss y 2) (hz : Loss z 2) (h : x+y+z=0) :
    Seen p x y z (-3 - max 0 (spread p x y z - 8)/6) := by
  rcases (show 0 ≤ spread p x y z from width_nn ..).eq_or_lt with he|hw
  · have f {u v : Ext p} (hu : Loss u 2) (hv : Loss v 2) : LocalTest p u v (-3) :=
      two_test hp hu hv (by norm_num) (by linarith [abs_nonneg (padVal u-padVal v)])
    exact ⟨-3,-3,-3,f hx hy,f hy hz,f hz hx,by rw [← he]; norm_num⟩
  refine pair_join hw (pay_two hp hx hy hz h rfl)
    (pay_two hp hy hz hx (rotateSum h) (rotateWidth ..))
    (pay_two hp hz hx hy (rotateSum (rotateSum h))
      ((rotateWidth ..).trans (rotateWidth ..))) ?_
  rcases le_total (spread p x y z) 8 with small | big
  · rw [max_eq_left (by linarith : spread p x y z - 8 ≤ 0),
      min_eq_right (by linarith : -3 + spread p x y z / 4 ≤ -1)]
    linarith
  rw [max_eq_right (by linarith : 0 ≤ spread p x y z - 8),
    min_eq_left (by linarith : -1 ≤ -3 + spread p x y z / 4)]
  linarith

end RudinMean
