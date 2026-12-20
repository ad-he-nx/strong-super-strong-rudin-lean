module

public import Pivot.SmallWideNumber

@[expose] public section

/-!
The only extra case at twenty hits has the ninth and tenth
positive offsets 67 and 78. The traversal follows the bit order and
the invariant in Evan Sinclair Smith's Pivot.SmallWideDFS. Here both
of these bits must survive and the slope comparison is non-strict.
-/
namespace RudinSmall.Plus.Corner
open RudinSmall.Dual

def probe (G : ℕ) : ℕ → ℕ → List ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | f+1,i,S,C =>
    if C.testBit 42 && C.testBit 31 then
      if i=9 then false else
      let h := top C
      let x := 109-h
      let A := C % (2^h)
      decide (C < 2^(h+1)) &&
        (decide (11*i < x) ||
         (probe G f i S A &&
          probe G f (i+1) (x::S) (clean A (forbid G x S))))
    else true

def finished (G : ℕ) := probe G 110 1 [0] (2^109-1)

variable {G i C : ℕ} {S : List ℕ} {s : Fin 11 → ℕ}

def live (s : Fin 11 → ℕ) (i : ℕ) (S : List ℕ) (C : ℕ) : Prop :=
  ∀ j : Fin 11, i ≤ j.val → C.testBit (109-s j) = true ∧ ∀ y ∈ S, y < s j

set_option maxHeartbeats 600000 in
theorem excludes (ok : allowed G (fun x => x ∈ Set.range s))
    (mono : StrictMono s) (tight : ∀ j : Fin 11, s j ≤ 11*j.val)
    (left : s 9 = 67) (right : s 10 = 78)
    (f : ℕ) (few : i ≤ 9) (lo : 0 < i)
    (active : ∀ y ∈ S, y ∈ Set.range s) (sort : S.Pairwise (· > ·))
    (old : live s i S C) (pass : probe G f i S C = true) : False := by
  induction f generalizing i S C with
  | zero => simp [probe] at pass
  | succ f ih =>
    let a : Fin 11 := ⟨i,by omega⟩
    have av : a.val = i := rfl
    have small : s a ≤ 11*i := tight a
    obtain ⟨bit,lt⟩ := old a av.ge
    have p := (old 9 few).1
    have q := (old 10 (show i ≤ 10 by omega)).1
    rw [left] at p
    rw [right] at q
    change C.testBit 42 = true at p
    change C.testBit 31 = true at q
    rw [probe, p, q, Bool.true_and, if_pos rfl] at pass
    by_cases h : i = 9
    · simp [h] at pass
    rw [if_neg h,Bool.and_eq_true,decide_eq_true_eq] at pass
    obtain ⟨cap,rest⟩ := pass
    have lb := lowest cap bit
    have okx : ¬ 11*i < 109-top C := by omega
    rw [decide_eq_false okx,Bool.false_or,Bool.and_eq_true] at rest
    obtain ⟨skip,take⟩ := rest
    have more (j : Fin 11) (j0 : i < j.val) : s a < s j :=
      mono (show a < j from j0)
    have bound (j : Fin 11) : s j ≤ 109 := by
      have := mono.monotone (show j ≤ 10 by change j.val ≤ 10; omega)
      omega
    by_cases found : s a = 109-top C
    · have mem : 109-top C ∈ Set.range s := ⟨a,found⟩
      rw [found] at lt
      refine ih (i:=i+1) (by omega) (by omega) (extend mem active)
        (List.pairwise_cons.mpr ⟨lt,sort⟩) ?_ take
      intro j j0
      obtain ⟨present,ys⟩ := old j (by omega)
      have l : 109-top C < s j := found ▸ more j j0
      have u := bound j
      have v := stay cap present l.ne' u
      have b := forbid_ok ok mem (show s j ∈ Set.range s from ⟨j,rfl⟩) l u active lt sort
      exact ⟨clean_ok v.2 b,extend (P:=fun y => y < s j) l ys⟩
    refine ih few lo active sort ?_ skip
    intro j j0
    obtain ⟨present,ys⟩ := old j j0
    have l : s a ≤ s j := mono.monotone (show a ≤ j from j0)
    exact ⟨(stay cap present (by omega) (bound j)).2,ys⟩

theorem complete (ok : allowed G (fun x => x ∈ Set.range s))
    (mono : StrictMono s) (zero : s 0 = 0)
    (tight : ∀ j : Fin 11, s j ≤ 11*j.val)
    (left : s 9 = 67) (right : s 10 = 78) (good : finished G = true) : False := by
  refine excludes ok mono tight left right 110 (by decide) (by decide) ?_ (by simp) ?_ good
  · simpa using (show 0 ∈ Set.range s from ⟨0,zero⟩)
  · intro j pos
    have high := mono.monotone (show j ≤ 10 by change j.val ≤ 10; omega)
    have low := mono (show 0 < j from pos)
    rw [Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
    exact ⟨by omega,by simpa using (show 0 < s j by omega)⟩

theorem join {G f i C A B x : ℕ} {S : List ℕ}
    (left : probe G f i S A = true)
    (right : probe G f (i+1) (x::S) B = true)
    (step : i ≠ 9 ∧ C < 2^(top C+1) ∧ x = 109-top C ∧
        A = C % (2^top C) ∧ B = clean A (forbid G x S)) :
    probe G (f+1) i S C = true := by
  obtain ⟨hi,cap,hx,ha,hb⟩ := step
  rw [probe,if_neg hi]
  split
  · dsimp only
    rw [Bool.and_eq_true,decide_eq_true_eq]
    refine ⟨cap,?_⟩
    rw [← hx,← ha,← hb,left,right]
    simp
  · rfl

end RudinSmall.Plus.Corner
