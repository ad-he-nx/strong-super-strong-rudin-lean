module

public import Pivot.Loss

@[expose] public section
set_option autoImplicit false

noncomputable section
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Beal.Cyclic.Fiber
open Real
open scoped Classical
namespace RudinPivot

/-! The two lifted roots in each of the three orientations. -/

def low (a b c : ℝ) := min a (min b c)
def width (a b c : ℝ) := a+b+c - 3*low a b c

lemma rotateLow (a b c : ℝ) : low b c a = low a b c := by
  simp only [low, min_comm, min_left_comm]

lemma rotateWidth (a b c : ℝ) : width b c a = width a b c := by
  unfold width
  rw [rotateLow a b c]
  ring

lemma width_nn (a b c : ℝ) : 0 ≤ width a b c := by
  have x : low a b c ≤ a := min_le_left ..
  have y : low a b c ≤ b := (min_le_right ..).trans (min_le_left ..)
  have z : low a b c ≤ c := (min_le_right ..).trans (min_le_right ..)
  unfold width
  linarith

variable {p : Nat.Primes}

abbrev Ext (p : Nat.Primes) : Type := PadicAlgCl p.val

def LocalTest (p : Nat.Primes) (x y : Ext p) (d : ℝ) : Prop :=
  ∀ r : Ext p, r^2 = x / (-y) →
  ∃ u v, Shape.square.Local p four.q r u ∧ Shape.square.Local p four.q (-r) v ∧
    2*d ≤ u+v

abbrev spread (p : Nat.Primes) (x y z : Ext p) := width (padVal x) (padVal y) (padVal z)

/-- Three orientations. The term w/6 is booked here and checked against
the actual two lifted minimum orders in the global application. -/
def Seen (p : Nat.Primes) (x y z : Ext p) (c : ℝ) : Prop :=
  ∃ d₀ d₁ d₂ : ℝ, LocalTest p x y d₀ ∧ LocalTest p y z d₁ ∧ LocalTest p z x d₂ ∧
     3 * (c + spread p x y z / 6) ≤ d₀ + d₁ + d₂

variable {x y z : Ext p} {a b d : ℝ}

lemma Seen.mono (h : Seen p x y z a) (he : b ≤ a) : Seen p x y z b := by
  obtain ⟨u,v,w,i,j,k,m⟩ := h
  exact ⟨u,v,w,i,j,k,by linarith⟩

lemma triLow (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) (h : x+y+z=0) :
    low (padVal x) (padVal y) (padVal z) = min (padVal x) (padVal y) := by
  have h' : x+y = -z := eq_neg_of_add_eq_zero_left h
  have t := valMin hx hy (by rw [h']; exact neg_ne_zero.mpr hz)
  rw [h', valNeg hz] at t
  exact (min_assoc ..).symm.trans (min_eq_left t)

lemma triSplit (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) (h : x+y+z=0) :
    (padVal x = padVal y ∧
     padVal z - low (padVal x) (padVal y) (padVal z) = spread p x y z) ∨
    (|padVal x-padVal y| = spread p x y z ∧
     padVal z - low (padVal x) (padVal y) (padVal z) = 0) := by
  have l := triLow hx hy hz h
  unfold spread width
  rw [l]
  by_cases e : padVal x = padVal y
  · left
    rw [e, min_self]
    exact ⟨rfl, by ring⟩
  have t := ((vExact_padVal hx).add_of_ne (vExact_padVal hy) e).padVal
  rw [eq_neg_of_add_eq_zero_left h, valNeg hz] at t
  right
  rcases lt_or_gt_of_ne e with u | u
  · rw [min_eq_left u.le] at t ⊢
    rw [abs_of_neg (sub_neg.mpr u)]
    constructor <;> linarith
  · rw [min_eq_right u.le] at t ⊢
    rw [abs_of_pos (sub_pos.mpr u)]
    constructor <;> linarith

lemma localInactive (hp : p.val ≠ 2)
    {r : Ext p} (hr : Loss r d) (hd : 0 ≤ d)
    (h1 : a ≤ 0) (h2 : a ≤ -d + |padVal r|/2) :
    Shape.square.Local p four.q r a := by
  refine .inactive hr.jet hd ?_
  simpa [Shape.vd, Shape.wild, Shape.n, hp] using le_min h1 h2

lemma localSame (hp : p.val ≠ 2) (h : Loss (x / -y) d) (hd : 0 ≤ d)
    (h1 : a ≤ 0) (h2 : a ≤ -d + |padVal (x / -y)| / 4) :
    LocalTest p x y a := by
  intro r hr
  have step (s : Ext p) (hs : s^2 = x / -y) : Shape.square.Local p four.q s a := by
    have t : Loss (s^2) d := by rwa [hs]
    apply localInactive hp (t.rootOdd hp) hd h1
    rw [valRoot hs h.ne, abs_div, abs_of_pos (show (0:ℝ) < 2 by norm_num)]
    linarith
  exact ⟨a,a,step r hr,step (-r) (by simpa using hr),by linarith⟩

lemma diffAtHigh (hx : Loss x 1) (hy : Loss y 1) (hz : Loss z 1) (h : x+y+z=0)
    (top : padVal x = padVal y) :
    JExact (x / -y - 1) (spread p x y z) (spread p x y z - 1) := by
  have eq : x / -y - 1 = -z / -y := by
    rw [← eq_neg_of_add_eq_zero_left h, add_div, div_neg y, div_self hy.ne]
    ring
  have vl := triLow hx.ne hy.ne hz.ne h
  rw [eq]
  apply (hz.neg.div hy.neg).atOrder
  rw [valDiv hz.neg.ne hy.neg.ne, valNeg hz.ne, valNeg hy.ne]
  unfold spread width
  rw [vl, top, min_self]
  ring

lemma gainNear (hp : p.val ≠ 2)
    {w : ℝ} (hw : 4 ≤ w) (h : JExact (x - 1) w (w - 1)) :
    ∀ r : Ext p, r^2 = x →
      ∃ u v, Shape.square.Local p four.q r u ∧ Shape.square.Local p four.q (-r) v ∧
        2*(0.54638*w) ≤ u+v := by
  have hx : JExact x 0 0 := by
    have t := (JExact.one (p:=p)).add_of_lt h.bound (by linarith)
    rw [show (1:Ext p)+(x-1)=x by ring] at t
    exact t.mono (le_min le_rfl (by linarith))
  have pay (y : Ext p) (hy : JExact y 0 0) : four.Pays y 0 0 :=
    ⟨le_rfl,hy.mono (by norm_num),by simpa using hy⟩
  have i : four.Input 4 0.54638 x 1 (0.54638*w) :=
    .mk (pay _ hx) (pay _ JExact.one) (by simp) h (.inr hw) le_rfl (by simp)
  intro r hr
  have step := i.gain valid_four (r:=r)
    (show r^four.k = x / 1 by simpa [Fiber.k] using hr)
  have lf : four.loss p.val = 0 := by
    simp [Fiber.loss, Fiber.s, Shape.vd, Shape.wild, Shape.n, hp]
  rw [lf, sub_zero] at step
  exact step

lemma testHigh (hp : p.val ≠ 2)
    (hx : Loss x 1) (hy : Loss y 1) (hz : Loss z 1) (h : x+y+z=0)
    (hw : 4 ≤ spread p x y z) :
    LocalTest p x y (0.54638 * (padVal z - low (padVal x) (padVal y) (padVal z))) := by
  rcases triSplit hx.ne hy.ne hz.ne h with ⟨same,e⟩ | ⟨op,e⟩
  · rw [e]
    exact gainNear hp hw (diffAtHigh hx hy hz h same)
  rw [e,mul_zero]
  apply localSame hp (hx.div hy.neg) zero_le_one le_rfl
  rw [valDiv hx.ne hy.neg.ne, valNeg hy.ne, op]
  linarith

lemma testLow (hp : p.val ≠ 2)
    (hx : Loss x 1) (hy : Loss y 1) (hz : Loss z 1) (h : x+y+z=0)
    (hw : spread p x y z < 4) :
    LocalTest p x y (-1 + spread p x y z / 4) := by
  have wn : 0 ≤ spread p x y z := width_nn ..
  rcases triSplit hx.ne hy.ne hz.ne h with ⟨same,_⟩ | ⟨op,_⟩
  · have h₀ : padVal (x / -y) = 0 := by rw [valDiv hx.ne hy.neg.ne,valNeg hy.ne,same,sub_self]
    have t := diffAtHigh hx hy hz h same
    have g : Loss (x / -y) (1 - spread p x y z / 4) := by
      have e := t.bound.add_min (JExact.one (p:=p)).bound
      rw [sub_add_cancel] at e
      refine ⟨(e.exact (vExact_padVal (hx.div hy.neg).ne)).mono ?_⟩
      rw [h₀]
      exact le_min (by linarith) (by linarith)
    apply localSame hp g (by linarith) (by linarith)
    rw [h₀, abs_zero]; linarith
  apply localSame hp (hx.div hy.neg) zero_le_one (by linarith)
  rw [valDiv hx.ne hy.neg.ne,valNeg hy.ne,op]

lemma rotateSum {R : Type*} [AddCommGroup R] {x y z : R} (h : x+y+z = 0) :
    y+z+x = 0 := by rw [add_comm, ← add_assoc, h]

lemma seenDeep (hp : p.val ≠ 2)
    (hx : Loss x 1) (hy : Loss y 1) (hz : Loss z 1) (h : x+y+z=0)
    (hw : 4 ≤ spread p x y z) :
    Seen p x y z (0.01546 * spread p x y z) := by
  have h' : 4 ≤ spread p y z x := (show spread p x y z = spread p y z x from (rotateWidth ..).symm) ▸ hw
  have h'' : 4 ≤ spread p z x y := (show spread p y z x = spread p z x y from (rotateWidth ..).symm) ▸ h'
  refine ⟨_,_,_,testHigh hp hx hy hz h hw,
    testHigh hp hy hz hx (rotateSum h) h',
    testHigh hp hz hx hy (rotateSum (rotateSum h)) h'',?_⟩
  rw [rotateLow (padVal y) (padVal z) (padVal x), rotateLow (padVal x) (padVal y) (padVal z)]
  unfold spread width
  linarith

lemma seenCharged (hp : p.val ≠ 2)
    (hx : Loss x 1) (hy : Loss y 1) (hz : Loss z 1) (h : x+y+z=0) :
    Seen p x y z (0.01546 * spread p x y z - 1) := by
  by_cases hw : 4 ≤ spread p x y z
  · exact (seenDeep hp hx hy hz h hw).mono (by linarith)
  push Not at hw
  have w₁ : spread p y z x = spread p x y z := rotateWidth ..
  have w₂ : spread p z x y = spread p x y z := (rotateWidth ..).trans w₁
  refine ⟨_,_,_,testLow hp hx hy hz h hw,
    testLow hp hy hz hx (rotateSum h) (by rwa [w₁]),
    testLow hp hz hx hy (rotateSum (rotateSum h)) (by rwa [w₂]),?_⟩
  rw [w₁,w₂]
  linarith [show 0 ≤ spread p x y z from width_nn ..]

lemma seenClean (hp : p.val ≠ 2) {k : ℕ}
    (hx : Clean x k) (hy : Clean y k) (hz : Clean z k) :
    Seen p x y z 0 := by
  have f {a b : Ext p} (ha : Clean a k) (hb : Clean b k) :
      LocalTest p a b 0 := by
    have h := ha.div hb.neg
    exact localSame hp (lossAtZero h) le_rfl le_rfl (by rw [h.padVal]; norm_num)
  refine ⟨0,0,0,f hx hy,f hy hz,f hz hx,?_⟩
  simp only [spread, width, low, hx.val.padVal, hy.val.padVal, hz.val.padVal, min_self]
  linarith

lemma seenTwo (hp : p.val = 2) (hx : Loss x 3) (hy : Loss y 3) (hz : Loss z 3) :
    Seen p x y z (-4 - spread p x y z / 6) := by
  have f {a b : Ext p} (ha : Loss a 3) (hb : Loss b 3) : LocalTest p a b (-4) := by
    intro r hr
    have g (s : Ext p) (hs : s^2 = a / -b) : Shape.square.Local p four.q s (-4) := by
      have w : Loss (s^2) 3 := by rw [hs]; exact ha.div hb.neg
      have d : Loss s 4 := by
        apply w.root.mono
        norm_num [dy, hp]
      refine .inactive d.jet (by norm_num) ?_
      norm_num [Shape.vd, Shape.n, Shape.wild, hp]
      linarith [abs_nonneg (padVal s)]
    exact ⟨-4,-4,g r hr,g (-r) (by simpa using hr),by norm_num⟩
  exact ⟨-4,-4,-4,f hx hy,f hy hz,f hz hx,by linarith⟩

end RudinPivot
