module

public import Pivot.SmallMasks

@[expose] public section

/-!
A true answer proves exclusion. Fuel exhaustion and a failed bound both
give false. No correctness property of the jump heuristic is assumed.
-/
set_option autoImplicit false
namespace RudinSmall

def jump (C i n : ℕ) : ℕ := if C < 2^(i+n) then i else i+n

def top (C : ℕ) : ℕ :=
  let i := jump C 0 32
  let i := jump C i 16
  let i := jump C i 8
  let i := jump C i 4
  let i := jump C i 2
  jump C i 1

def scan (G : ℕ) : ℕ → ℕ → List ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | fuel+1, k, S, C =>
    if k = 0 then false else
    if C = 0 then true else
    let h := top C
    let x := 50-h
    let rest := C % (2^h)
    decide (C < 2^(h+1)) &&
      (scan G fuel k S rest &&
       scan G fuel (k-1) (x::S) (clean rest (forbid G x S)))

def possible (P : ℕ → Prop) (S : List ℕ) (C : ℕ) (Y : Finset ℕ) : Prop :=
  ∀ y ∈ Y, P y ∧ y≤50 ∧ C.testBit (50-y) = true ∧ ∀ u ∈ S, u<y

variable {P : ℕ → Prop} {G C h y k : ℕ} {S : List ℕ} {Y : Finset ℕ}

lemma bit_order (hi : C < 2^(h+1)) (bit : C.testBit (50-y) = true)
    (hy : y ≠ 50-h) (ymax : y ≤ 50) : 50-y < h ∧ 50-h < y := by
  have cap : 50-y < h+1 := by
    apply Nat.lt_of_not_ge
    intro bad
    exact (Nat.ge_two_pow_of_testBit bit).not_gt
      (hi.trans_le (Nat.pow_le_pow_right (by decide) bad))
  omega

lemma stay {y : ℕ} (hi : C < 2^(h+1)) (bit : C.testBit (50-y) = true)
    (hy : y ≠ 50-h) (ymax : y≤50) :
    50-h < y ∧ (C % (2^h)).testBit (50-y) = true := by
  have u := bit_order hi bit hy ymax
  rw [Nat.testBit_mod_two_pow,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨by omega,by omega,bit⟩

lemma stay_all (hi : C < 2^(h+1)) (old : possible P S C Y)
    (miss : 50-h ∉ Y) : possible P S (C % (2^h)) Y := by
  intro y hy
  obtain ⟨py,cap,bit,lt⟩ := old y hy
  have ys : y ≠ 50-h := fun e => miss (e ▸ hy)
  exact ⟨py,cap,(stay hi bit ys cap).2,lt⟩

lemma take_all (ok : allowed G P) (hi : C < 2^(h+1)) (old : possible P S C Y)
    (sort : S.Pairwise (· > ·)) (valid : ∀ u ∈ S, P u) (hit : 50-h ∈ Y) :
    possible P ((50-h)::S) (clean (C % (2^h)) (forbid G (50-h) S)) (Y.erase (50-h)) := by
  intro y hy
  obtain ⟨ne,yin⟩ := Finset.mem_erase.mp hy
  obtain ⟨py,cap,bit,lt⟩ := old y yin
  obtain ⟨px,_,_,lx⟩ := old _ hit
  obtain ⟨xy,keep⟩ := stay hi bit ne cap
  refine ⟨py,cap,clean_ok keep (forbid_ok ok px py xy cap valid lx sort),?_⟩
  intro u hu
  rcases List.mem_cons.mp hu with rfl | t
  · exact xy
  exact lt u t

lemma add_valid {x : ℕ} (px : P x) (ok : ∀ u ∈ S, P u) :
    ∀ u ∈ x::S, P u := by
  intro u hu
  rcases List.mem_cons.mp hu with rfl | t
  · exact px
  exact ok u t

set_option maxHeartbeats 800000 in
lemma exclusion (ok : allowed G P) (fuel : ℕ) (okS : ∀ u ∈ S, P u)
    (sort : S.Pairwise (· > ·)) (old : possible P S C Y) (size : Y.card = k)
    (pass : scan G fuel k S C = true) : False := by
  induction fuel generalizing k S C Y with
  | zero => simp [scan] at pass
  | succ fuel ih =>
    rw [scan] at pass
    by_cases hk : k = 0
    · simp [hk] at pass
    rw [if_neg hk] at pass
    by_cases hc : C = 0
    · obtain ⟨y,hy⟩ := Finset.card_pos.mp (show 0 < Y.card by omega)
      have h := (old y hy).2.2.1
      simp [hc] at h
    rw [if_neg hc,Bool.and_eq_true,decide_eq_true_eq,Bool.and_eq_true] at pass
    obtain ⟨hi,skip,take⟩ := pass
    by_cases hit : 50-top C ∈ Y
    · obtain ⟨px,_,_,lx⟩ := old _ hit
      have e : (Y.erase (50-top C)).card = k-1 := by
        rw [Finset.card_erase_of_mem hit,size]
      exact ih (add_valid px okS) (List.pairwise_cons.mpr ⟨lx,sort⟩) (take_all ok hi old sort okS hit) e take
    exact ih okS sort (stay_all hi old hit) size skip

end RudinSmall
