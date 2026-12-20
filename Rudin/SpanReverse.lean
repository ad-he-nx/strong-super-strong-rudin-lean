/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.SpanCount
public import Pivot.SmallPop

@[expose] public section


/-!
Verified search with the reverse-bit convention of proof/audit/search.cpp.
Mask translation and the skip/take invariant are adapted from Evan Sinclair
Smith, Pivot.SmallWideMasks, SmallWideTop, SmallPop and SmallWideDFS.
The geometry is Kravatskiy's 21-point window of diameter 1800.
-/
namespace Rudin.Span.Reverse
open RudinSmall
set_option maxHeartbeats 800000
set_option exponentiation.threshold 2048

def allowed (G : Masks) (P : ℕ → Prop) : Prop :=
  ∀ u v x y : ℕ, P u → P v → P x → P y → u<v → v<x → x<y → y≤1800 →
    (G (v-u) (x-u)).testBit (1800-(y-u)) = false

def forbidOne (G : Masks) (x v : ℕ) : List ℕ → ℕ
  | [] => 0
  | u::tail => (G (v-u) (x-u) >>> u) ||| forbidOne G x v tail

def forbid (G : Masks) (x : ℕ) : List ℕ → ℕ
  | [] => 0
  | v::tail => forbidOne G x v tail ||| forbid G x tail

variable {G : Masks} {C : ℕ} {P : ℕ → Prop} {x v y i : ℕ} {S : List ℕ}

lemma forbidOne_ok (ok : allowed G P) (hv : P v) (hx : P x) (hy : P y)
    (vx : v<x) (xy : x<y) (ymax : y≤1800)
    (hs : ∀ u ∈ S, P u) (lt : ∀ u ∈ S, u<v) :
    (forbidOne G x v S).testBit (1800-y) = false := by
  induction S with
  | nil => exact Nat.zero_testBit _
  | cons u t ih =>
    have a := ok u v x y (hs _ List.mem_cons_self) hv hx hy
      (lt _ List.mem_cons_self) vx xy ymax
    have b := ih (fun z hz => hs z (List.mem_cons_of_mem _ hz))
      (fun z hz => lt z (List.mem_cons_of_mem _ hz))
    have e : u + (1800-y) = 1800-(y-u) := by
      have := lt _ List.mem_cons_self
      omega
    rw [forbidOne,Nat.testBit_or,Nat.testBit_shiftRight,e,a,b]
    rfl

lemma forbid_ok (ok : allowed G P) (hx : P x) (hy : P y)
    (xy : x<y) (ymax : y≤1800)
    (hs : ∀ u ∈ S, P u) (lt : ∀ u ∈ S, u<x) (sort : S.Pairwise (· > ·)) :
    (forbid G x S).testBit (1800-y) = false := by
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


variable {s : Fin 21 → ℕ}

def active (s : Fin 21 → ℕ) (i : ℕ) (S : List ℕ) (C : ℕ) : Prop :=
  ∀ j : Fin 21, i ≤ j.val → C.testBit (1800-s j) = true ∧ ∀ u ∈ S, u < s j

lemma enough (mono : StrictMono s) (cap : ∀ j, s j ≤ 1800)
    (n : ℕ) (len : i+n ≤ 21)
    (bits : ∀ j : Fin 21, i ≤ j.val → j.val < i+n → C.testBit (1800-s j) = true) :
    sparse n C = false := by
  induction n generalizing C with
  | zero => rfl
  | succ n ih =>
    let k : Fin 21 := ⟨i+n,by omega⟩
    have ke : k.val=i+n := rfl
    have bit := bits k (by omega) (by omega)
    have pos : C ≠ 0 := by intro h;simp [h] at bit
    rw [sparse,ite_eq_right pos]
    apply ih (by omega)
    intro u hu hv
    have d : s u < s k := mono (by rw [Fin.lt_def,ke];omega)
    exact bit_stays bit (bits u hu (by omega)) (by have := cap k;omega)

def dfs (G : Masks) : ℕ → ℕ → List ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | f+1,i,S,C =>
      if i=21 then false else
      if sparse (21-i) C then true else
      let x := 1800-C.log2
      let A := C % (2^C.log2)
      decide (90*i < x) ||
        (dfs G f i S A && dfs G f (i+1) (x::S) (Dual.clean A (forbid G x S)))

lemma position (bit : C.testBit (1800-y) = true) : 1800-y ≤ C.log2 := by
  have t := (Nat.ge_two_pow_of_testBit bit).trans_lt Nat.lt_log2_self
  exact Nat.le_of_lt_succ (lt_of_not_ge fun h =>
    t.not_ge (Nat.pow_le_pow_right (by decide : 0<2) h))

lemma retained (cap : y ≤ 1800) (bit : C.testBit (1800-y) = true)
    (later : 1800-C.log2 < y) : (C % (2^C.log2)).testBit (1800-y) = true := by
  rw [Nat.testBit_mod_two_pow,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨by omega,bit⟩

theorem survives (ok : allowed G (fun x => x ∈ Set.range s))
    (mono : StrictMono s) (tight : ∀ j : Fin 21, s j ≤ 90*j.val)
    (f : ℕ) (few : i ≤ 21)
    (mem : ∀ y ∈ S, y ∈ Set.range s) (sort : S.Pairwise (· > ·))
    (old : active s i S C) (pass : dfs G f i S C = true) : False := by
  have cap (j : Fin 21) : s j ≤ 1800 := by have := tight j;omega
  induction f generalizing i S C with
  | zero => simp [dfs] at pass
  | succ f ih =>
    rw [dfs] at pass
    by_cases endpt : i=21
    · simp [endpt] at pass
    let a : Fin 21 := ⟨i,by omega⟩
    have av : a.val = i := rfl
    have small : s a ≤ 90*i := tight a
    obtain ⟨bit,lt⟩ := old a av.ge
    have room := enough (i:=i) (C:=C) mono cap (21-i) (by omega)
      (fun j hj _ => (old j hj).1)
    have low := position bit
    have valid : ¬ 90*i < 1800-C.log2 := by omega
    simp only [ite_eq_right endpt,room,Bool.false_eq_true,ite_false,decide_eq_false valid,
      Bool.false_or,Bool.and_eq_true] at pass
    obtain ⟨skip,take⟩ := pass
    by_cases found : s a = 1800-C.log2
    · have hmem : 1800-C.log2 ∈ Set.range s := ⟨a,found⟩
      rw [found] at lt
      refine ih (i:=i+1) (by omega) (Dual.extend hmem mem)
        (List.pairwise_cons.mpr ⟨lt,sort⟩) ?_ take
      intro j j0
      obtain ⟨present,ys⟩ := old j (by omega)
      have late : 1800-C.log2 < s j := found ▸ mono (show a < j from j0)
      have b := forbid_ok ok hmem (show s j ∈ Set.range s from ⟨j,rfl⟩)
        late (cap j) mem lt sort
      exact ⟨Dual.clean_ok (retained (cap j) present late) b,
        Dual.extend (P:=fun y => y < s j) late ys⟩
    refine ih few mem sort ?_ skip
    intro j j0
    obtain ⟨present,ys⟩ := old j j0
    have l : s a ≤ s j := mono.monotone (show a ≤ j from j0)
    exact ⟨retained (cap j) present (by omega),ys⟩

def branch (G : Masks) (b c : ℕ) :=
  dfs G 1801 3 [c,b,0] (Dual.clean (2^(1800-c)-1) (G b c))

def allBranches (G : Masks) :=
  Rudin.Test.scan (fun b => Rudin.Test.scan (branch G b) (b+1) (180-b)) 1 90

theorem complete (ok : allowed G (fun x => x ∈ Set.range s)) (mono : StrictMono s)
    (zero : s 0 = 0) (tight : ∀ j : Fin 21, s j ≤ 90*j.val)
    (pass : allBranches G = true) : False := by
  have b : 0 < s 1 := zero ▸ mono (by decide : (0:Fin 21)<1)
  have c := mono (by decide : (1:Fin 21)<2)
  have hb : s 1 ≤ 90 := tight 1
  have hc : s 2 ≤ 180 := tight 2
  rw [allBranches,Rudin.Test.scan_iff] at pass
  have t := pass (s 1) b (by omega)
  rw [Rudin.Test.scan_iff] at t
  have chosen := t (s 2) c (by omega)
  have hz : 0 ∈ Set.range s := ⟨0,zero⟩
  have h1 : s 1 ∈ Set.range s := ⟨1,rfl⟩
  have h2 : s 2 ∈ Set.range s := ⟨2,rfl⟩
  refine survives ok mono tight 1801 (by decide : 3 ≤ 21)
    (S:=[s 2,s 1,0]) ?_ ?_ ?_ chosen
  · simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro u (rfl|rfl|rfl) <;> assumption
  · simp [c,b,b.trans c]
  · intro j hj
    have l : s 2 < s j := mono (show (2:Fin 21)<j from hj)
    have d : s j ≤ 1800 := by have := tight j;omega
    have hh := ok _ _ _ _ hz h1 h2 ⟨j,rfl⟩ b c l d
    simp only [Nat.sub_zero] at hh
    refine ⟨Dual.clean_ok ?_ hh,by simp [l,c.trans l,b.trans (c.trans l)]⟩
    rw [Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
    omega

end Rudin.Span.Reverse
