/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.SpanMasks

@[expose] public section


/-!
Verified search on increasing offset lists. As in Kravatskiy's
rank_window.cpp a new hit contributes one constraint for each pair of
earlier hits. The union of forbidden offsets is stored as a natural
number. The search also checks the number of remaining positions.
-/
namespace Rudin.Span.Search
open Finset Band

def add (D : Masks) (y z : ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: xs => (D (y-x) (z-x) <<< x) ||| add D y z xs

def update (D : Masks) (z : ℕ) : List ℕ → ℕ
  | [] => 0
  | y :: ys => add D y z ys ||| update D z ys

def room (last top b : ℕ) : ℕ :=
  ((Ioc last top).filter fun t => b.testBit t = false).card

def visit (D : Masks) (limit : ℕ → ℕ) (top : ℕ) : ℕ → ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, _, _, _, _ => false
  | f+1, k, z, b, prev =>
      if room z top b < f+1 then true
      else Rudin.Test.scan (fun y =>
        b.testBit y || visit D limit top f (k+1) y (b ||| update D y prev) (y::prev))
        (z+1) (min top (limit (k+1)) - z)

def run (D : Masks) (K : ℕ) (limit : ℕ → ℕ) :=
  visit D limit (limit K) K 0 0 0 [0]

/-- Every actual packet of K+1 hits has this shape after translation. -/
structure Packet (D : Masks) (K : ℕ) (limit s : ℕ → ℕ) : Prop where
  start : s 0 = 0
  rise : ∀ ⦃i j⦄, i < j → j ≤ K → s i < s j
  bound : ∀ i, i ≤ K → s i ≤ limit i
  safe : ∀ ⦃i j k t⦄, i < j → j < k → k < t → t ≤ K →
    (D (s j-s i) (s k-s i)).testBit (s t-s i) = false

variable {D : Masks} {K : ℕ} {limit s : ℕ → ℕ}

theorem clear_add {y z u : ℕ} {xs : List ℕ}
    (h : ∀ x ∈ xs, (D (y-x) (z-x) <<< x).testBit u = false) :
    (add D y z xs).testBit u = false := by
  induction xs with
  | nil => simp [add]
  | cons x xs ih =>
    rw [add,Nat.testBit_or,h _ List.mem_cons_self,
      ih (fun a ha => h a (List.mem_cons_of_mem _ ha)),Bool.false_or]

theorem clear_update (p : Packet D K limit s) {j k t : ℕ}
    (hj : j < k) (hk : k < t) (ht : t ≤ K) :
    (update D (s k) (history s 0 j)).testBit (s t) = false := by
  induction j with
  | zero => simp [history,update,add]
  | succ j ih =>
    rw [history,Nat.zero_add,p.start,Nat.sub_zero,update,Nat.testBit_or,ih (by omega),Bool.or_false]
    apply clear_add
    intro x hx
    obtain ⟨i,_,hi,rfl⟩ := mem_history hx
    rw [p.start,Nat.sub_zero,Nat.testBit_shiftLeft,p.safe (by omega) hj hk ht,Bool.and_false]

theorem enough (p : Packet D K limit s) {k b : ℕ}
    (h : ∀ i, k < i → i ≤ K → b.testBit (s i) = false) :
    K-k ≤ room (s k) (limit K) b := by
  rw [←Nat.card_Ioc]
  apply Finset.card_le_card_of_injOn s
  · intro i hi
    obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hi
    have le : s i ≤ s K := by
      rcases h₂.eq_or_lt with e|e
      · exact le_of_eq (congrArg s e)
      · exact (p.rise e le_rfl).le
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨p.rise h₁ h₂,le.trans (p.bound _ le_rfl)⟩,h i h₁ h₂⟩
  · intro x hx y hy eq
    rcases lt_trichotomy x y with h|h|h
    · exact False.elim ((p.rise h (mem_Ioc.mp hy).2).ne eq)
    · exact h
    · exact False.elim ((p.rise h (mem_Ioc.mp hx).2).ne eq.symm)

theorem survives (p : Packet D K limit s) (f k b : ℕ) (len : k+f = K)
    (h : ∀ i, k < i → i ≤ K → b.testBit (s i) = false) :
    visit D limit (limit K) f k (s k) b (history s 0 k) = false := by
  induction f generalizing k b with
  | zero => rfl
  | succ f ih =>
    apply Bool.eq_false_iff.mpr
    intro ht
    have space := enough p h
    rw [visit,ite_eq_right (by omega),Rudin.Test.scan_iff] at ht
    have lo := p.rise (by omega : k < k+1) (by omega)
    have hi := p.bound (k+1) (by omega)
    have last : s (k+1) ≤ limit K := by
      by_cases endpt : k+1=K
      · rwa [endpt] at hi ⊢
      · exact (p.rise (by omega : k+1<K) le_rfl).le.trans (p.bound K le_rfl)
    have hit := ht (s (k+1)) (by omega) (by omega)
    have rest := ih (k+1) (b ||| update D (s (k+1)) (history s 0 k)) (by omega)
      (by
        intro i hi hin
        rw [Nat.testBit_or,h i (by omega) hin,
          clear_update p (by omega) hi hin,Bool.false_or])
    rw [history,Nat.zero_add,p.start,Nat.sub_zero] at rest
    simp [rest,h (k+1) (by omega) (by omega)] at hit

theorem sound (p : Packet D K limit s) : run D K limit = false := by
  have he := survives p K 0 0 (by omega) (by simp)
  rwa [p.start,history] at he

theorem packet_of_block {P : Parameters} (valid : ValidMasks P D)
    {n : ℕ} {q a : ℤ} {v : ℕ → ℕ} (r : Rival n q a v)
    (hc : ValueBound n q a v P.H) (floor : P.B ≤ q.natAbs)
    {l : ℕ} (endpt : l+K ≤ n) (wide : v (l+K) - v l ≤ P.W) (many : P.J ≤ K+1)
    (tight : ∀ i, i ≤ K → v (l+i)-v l ≤ limit i) :
    Packet D K limit (fun i => v (l+i)-v l) := by
  refine ⟨by simp,?_,tight,?_⟩
  · intro i j ij hj
    have := r.rise (l+i) (l+j) (by omega) (by omega)
    have := r.le (by omega : l ≤ l+i) (by omega)
    omega
  · intro i j k t ij jk kt tm
    have h := valid r hc floor endpt wide (by omega)
      (i:=l+i) (j:=l+j) (k:=l+k) (t:=l+t)
      (by omega) (by omega) (by omega) (by omega) (by omega)
    have hv := r.le (by omega : l ≤ l+i) (by omega)
    simpa only [Nat.sub_sub_sub_cancel_right hv] using h

end Rudin.Span.Search
