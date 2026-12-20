module

public import Pivot.WindowHypotheses

@[expose] public section

/-! In a quartet row, distance d occupies bit 109-d.
A right shift by u translates that row to base mark u. -/
set_option autoImplicit false
namespace RudinSmall.Dual

def offset (b c : ℕ) : ℕ := 110 * ((c-2)*(c-1)/2 + (b-1))

def row (G b c : ℕ) : ℕ := (G >>> offset b c) % (2^110)

/-- At this stage each test of a bit is an arithmetic hypothesis. -/
def allowed (G : ℕ) (P : ℕ → Prop) : Prop :=
  ∀ u v x y : ℕ, P u → P v → P x → P y → u<v → v<x → x<y → y≤109 →
    (row G (v-u) (x-u)).testBit (109-(y-u)) = false

def forbidOne (G x v : ℕ) : List ℕ → ℕ
  | [] => 0
  | u::tail => (row G (v-u) (x-u) >>> u) ||| forbidOne G x v tail

def forbid (G x : ℕ) : List ℕ → ℕ
  | [] => 0
  | v::tail => forbidOne G x v tail ||| forbid G x tail

def clean (C B : ℕ) : ℕ := (C ||| B) ^^^ B

def initial (width : ℕ) : ℕ := (2^(width-1)-1) <<< (110-width)

variable {G C : ℕ} {P : ℕ → Prop} {x v y i : ℕ} {S : List ℕ}

lemma forbidOne_ok (ok : allowed G P) (hv : P v) (hx : P x) (hy : P y)
    (vx : v<x) (xy : x<y) (ymax : y≤109)
    (hs : ∀ u ∈ S, P u) (lt : ∀ u ∈ S, u<v) :
    (forbidOne G x v S).testBit (109-y) = false := by
  induction S with
  | nil => exact Nat.zero_testBit _
  | cons u t ih =>
    have a := ok u v x y (hs _ List.mem_cons_self) hv hx hy
      (lt _ List.mem_cons_self) vx xy ymax
    have b := ih (fun z hz => hs z (List.mem_cons_of_mem _ hz))
      (fun z hz => lt z (List.mem_cons_of_mem _ hz))
    have e : u + (109-y) = 109-(y-u) := by
      have := lt _ List.mem_cons_self
      omega
    rw [forbidOne,Nat.testBit_or,Nat.testBit_shiftRight,e,a,b]
    rfl

lemma forbid_ok (ok : allowed G P) (hx : P x) (hy : P y)
    (xy : x<y) (ymax : y≤109)
    (hs : ∀ u ∈ S, P u) (lt : ∀ u ∈ S, u<x) (sort : S.Pairwise (· > ·)) :
    (forbid G x S).testBit (109-y) = false := by
  induction S with
  | nil => exact Nat.zero_testBit _
  | cons v t ih =>
    obtain ⟨hv,ht⟩ := List.pairwise_cons.mp sort
    have keep : ∀ u ∈ t, P u := fun u h => hs u (List.mem_cons_of_mem _ h)
    have a := forbidOne_ok ok (hs _ List.mem_cons_self) hx hy
      (lt _ List.mem_cons_self) xy ymax keep hv
    have b := ih keep (fun u h => lt u (List.mem_cons_of_mem _ h)) ht
    rw [forbid,Nat.testBit_or,a,b]
    rfl

lemma clean_ok {B : ℕ} (h : C.testBit i = true) (b : B.testBit i = false) :
    (clean C B).testBit i = true := by
  rw [clean,Nat.testBit_xor,Nat.testBit_or,b,h]
  rfl

lemma initial_ok {width : ℕ} (h : 0<y) (hy : y<width) (bound : width≤110) :
    (initial width).testBit (109-y) = true := by
  rw [initial,Nat.testBit_shiftLeft,Nat.testBit_two_pow_sub_one,
    Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq]
  omega

end RudinSmall.Dual
