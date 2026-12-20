module

public import Pivot.SmallWideTop

@[expose] public section

/-!
Enumerate positive offsets in increasing order. Bit 109−x allows x.
The i-th offset is below 11i. At least one offset also saves 33,
so if index ten is reached without a saving, it must be at most 77.
-/
set_option autoImplicit false
namespace RudinSmall.Dual

def scan (G : ℕ) : ℕ → ℕ → Bool → List ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | f+1,i,met,S,C =>
    if C=0 then true else
    if i=10 then !met && decide (C < 4294967296) else
    let h := top C
    let x := 109-h
    let A := C % (2^h)
    decide (C < 2^(h+1)) &&
      (decide (11*i ≤ x) ||
       (scan G f i met S A &&
        scan G f (i+1) (met || decide (x+33 ≤ 11*i)) (x::S) (clean A (forbid G x S))))

/-- All unseen entries remain possible, and there must still be a saving
among them unless one is already certified by the prefix. -/
def Pending (s : Fin 11 → ℕ) (i : ℕ) (met : Bool) (S : List ℕ) (C : ℕ) : Prop :=
  (∀ j : Fin 11, i ≤ j.val →
    C.testBit (109-s j) = true ∧ ∀ y ∈ S, y < s j) ∧
  (met = false → ∃ j : Fin 11, i ≤ j.val ∧ s j+33 ≤ 11*j.val)

variable {G i C : ℕ} {met : Bool} {S : List ℕ} {s : Fin 11 → ℕ}

lemma last (old : Pending s 10 met S C) (_pos : C ≠ 0)
    (ok : (!met && decide (C < 4294967296)) = true) : False := by
  rw [Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at ok
  obtain ⟨j,lo,save⟩ := old.2 ok.1
  have bit := (old.1 j lo).1
  have b : 32 ≤ 109-s j := by omega
  have le := Nat.pow_le_pow_right (show 0 < 2 by decide) b
  have a : 4294967296 ≤ C := le.trans (Nat.ge_two_pow_of_testBit bit)
  exact ok.2.not_ge a

lemma extend {a : ℕ} {P : ℕ → Prop} (pa : P a) (ps : ∀ x ∈ S, P x) :
    ∀ x ∈ a::S, P x := by
  intro x hx
  exact (List.mem_cons.mp hx).elim (fun e => e.symm ▸ pa) (ps x)

set_option maxHeartbeats 420000 in
theorem excludes (ok : allowed G (fun x => x ∈ Set.range s))
    (mono : StrictMono s) (tight : ∀ j : Fin 11, 0 < j.val → s j < 11*j.val)
    (f : ℕ) (few : i ≤ 10) (lo : 0 < i)
    (active : ∀ y ∈ S, y ∈ Set.range s) (sort : S.Pairwise (· > ·))
    (old : Pending s i met S C) (pass : scan G f i met S C = true) : False := by
  induction f generalizing i met S C with
  | zero => simp [scan] at pass
  | succ f ih =>
    let a : Fin 11 := ⟨i,by omega⟩
    have av : a.val = i := rfl
    have small : s a < 11*i := tight a lo
    obtain ⟨bit,lt⟩ := old.1 a av.ge
    have nz : C ≠ 0 := by intro e; simp [e] at bit
    rw [scan,if_neg nz] at pass
    by_cases h : i = 10
    · rw [if_pos h] at pass
      have old' : Pending s 10 met S C := h ▸ old
      exact last old' nz pass
    rw [if_neg h,Bool.and_eq_true,decide_eq_true_eq] at pass
    obtain ⟨cap,rest⟩ := pass
    have lb := lowest cap bit
    have okx : ¬ 11*i ≤ 109-top C := by omega
    rw [decide_eq_false okx,Bool.false_or,Bool.and_eq_true] at rest
    obtain ⟨skip,take⟩ := rest
    have more (j : Fin 11) (j0 : i < j.val) : s a < s j :=
      mono (show a < j from j0)
    have bound (j : Fin 11) (j0 : i ≤ j.val) : s j ≤ 109 := by
      have u := tight j (by omega)
      omega
    by_cases found : s a = 109-top C
    · have mem : 109-top C ∈ Set.range s := ⟨a,found⟩
      rw [found] at lt
      refine ih (i:=i+1) (by omega) (by omega) (extend mem active)
        (List.pairwise_cons.mpr ⟨lt,sort⟩) ?_ take
      constructor
      · intro j j0
        obtain ⟨present,ys⟩ := old.1 j (by omega)
        have l : 109-top C < s j := found ▸ more j j0
        have u := bound j (by omega)
        have v := stay cap present l.ne' u
        have b := forbid_ok ok mem (show s j ∈ Set.range s from ⟨j,rfl⟩) l u active lt sort
        exact ⟨clean_ok v.2 b,extend (P:=fun y => y < s j) l ys⟩
      intro bad
      rw [Bool.or_eq_false_iff,decide_eq_false_iff_not] at bad
      obtain ⟨j,j0,saved⟩ := old.2 bad.1
      refine ⟨j,?_,saved⟩
      by_contra! t
      have ej : j = a := Fin.ext (by omega)
      subst j
      omega
    refine ih few lo active sort ⟨?_,old.2⟩ skip
    intro j j0
    obtain ⟨present,ys⟩ := old.1 j j0
    have l : s a ≤ s j := mono.monotone (show a ≤ j from j0)
    exact ⟨(stay cap present (by omega) (bound j j0)).2,ys⟩

def starts (G : ℕ) := scan G 110 1 false [0] (2^109-1)

theorem complete (ok : allowed G (fun x => x ∈ Set.range s))
    (mono : StrictMono s) (zero : s 0 = 0)
    (tight : ∀ j : Fin 11, 0 < j.val → 0 < s j ∧ s j ≤ 11*j.val-1)
    (saving : ∃ j : Fin 11, 4 ≤ j.val ∧ s j+33 ≤ 11*j.val)
    (good : starts G = true) : False := by
  have t (j : Fin 11) (pos : 0 < j.val) : s j < 11*j.val := by
    have := tight j pos
    omega
  refine excludes ok mono t 110 (by decide) (by decide) ?_ (by simp) ⟨?_,?_⟩ good
  · simpa using (show 0 ∈ Set.range s from ⟨0,zero⟩)
  · intro j pos
    have cap := tight j pos
    rw [Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
    exact ⟨by omega,by simpa using cap.1⟩
  · intro _
    obtain ⟨j,lo,h⟩ := saving
    exact ⟨j,by omega,h⟩

theorem join {G f i C A B x : ℕ} {S : List ℕ} {met next : Bool}
    (left : scan G f i met S A = true)
    (right : scan G f (i+1) next (x::S) B = true)
    (step : i ≠ 10 ∧ 0 < C ∧ C < 2^(top C+1) ∧ x = 109-top C ∧
        A = C % (2^top C) ∧ B = clean A (forbid G x S) ∧
        next = (met || decide (x+33 ≤ 11*i))) : scan G (f+1) i met S C = true := by
  obtain ⟨hi,hc,cap,hx,ha,hb,hm⟩ := step
  rw [scan,if_neg (Nat.ne_of_gt hc),if_neg hi,Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨cap,?_⟩
  rw [← hx,← ha,← hb,← hm,left,right]
  simp

end RudinSmall.Dual
