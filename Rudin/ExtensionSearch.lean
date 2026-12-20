/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.ExtensionBits

@[expose] public section


/-! Only the pairs ending at the new hit need to be added to the forbidden
offsets. The old exclusions carry forward to every later hit. -/
namespace Rudin.Elliptic.Row.Extension
open Band

def addRow (bits y z : ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: xs => stop bits x y z ||| addRow bits y z xs

def update (bits z : ℕ) : List ℕ → ℕ
  | [] => 0
  | y :: ys => addRow bits y z ys ||| update bits z ys

def floorHit (n : ℕ) : ℕ → List ℕ → ℕ
  | _, [] => 0
  | d, x::xs => max (x + spacing n d) (floorHit n (d+1) xs)

def explore (n bits : ℕ) : ℕ → ℕ → List ℕ → Bool
  | 0, _, _ => false
  | f+1, mask₀, s =>
    let lo := floorHit n 1 s
    let width := pos n + 1 - spacing n f - lo
    (List.range' lo width).all fun y =>
      mask₀.testBit y || explore n bits f (mask₀ ||| update bits y s) (y::s)

variable {n : ℕ} {a q : ℤ} {v : ℕ → ℕ} {ts : List Row}
    (h : Checked n (pos n) ts) (hp : pos n < 64)
    (r : Rival n q a v) (hc : Capped n q a v)

theorem addRow_clear {xs : List ℕ} {bits y z l : ℕ}
    (h₀ : ∀ x ∈ xs, (stop bits x y z).testBit l = false) :
    (addRow bits y z xs).testBit l = false := by
  induction xs with
  | nil => simp [addRow]
  | cons x xs ih =>
    rw [addRow,Nat.testBit_or,h₀ _ List.mem_cons_self,
      ih (fun a ha => h₀ a (List.mem_cons_of_mem _ ha)),Bool.false_or]

include h hp r hc in
theorem update_clear {j k l : ℕ} (hj : j < k) (hk : k < l) (hl : l ≤ n) :
    (update (mask ts) (v k) (history v 0 j)).testBit (v l) = false := by
  induction j with
  | zero => simp [history,update,addRow]
  | succ j ih =>
    rw [history,Nat.zero_add,r.start,Nat.sub_zero,update,Nat.testBit_or,ih (by omega),Bool.or_false]
    apply addRow_clear
    intro x hx
    obtain ⟨i,_,hi,rfl⟩ := mem_history hx
    rw [r.start,Nat.sub_zero]
    exact stop_ok h hp r hc (by omega) hj hk hl

include r hc in
theorem floor_le (hb : Before n) {k l d : ℕ} (hk : k+d = l) (hl : l ≤ n) :
    floorHit n d (history v 0 k) ≤ v l := by
  induction k generalizing d with
  | zero =>
    have hh := r.distance hc hb 0 d (by omega)
    rw [hk] at hh
    simp [floorHit,history] 
    simpa [r.start] using hh
  | succ k ih =>
    have hh := r.distance hc hb (k+1) d (by omega)
    rw [hk] at hh
    rw [history,Nat.zero_add,r.start,Nat.sub_zero,floorHit]
    exact max_le hh (ih (d:=d+1) (by omega))

include h hp r hc in
theorem explore_false (hb : Before n) (f k : ℕ) (hf : k+f = n) (b : ℕ)
    (hc' : ∀ i, k < i → i ≤ n → b.testBit (v i) = false) :
    explore n (mask ts) f b (history v 0 k) = false := by
  induction f generalizing k b with
  | zero => rfl
  | succ f ih =>
    apply Bool.eq_false_iff.mpr
    intro ht
    have hu := r.distance hc hb (k+1) f (by omega)
    rw [show k+1+f = n by omega] at hu
    have hl := floor_le r hc hb (k:=k) (d:=1) rfl (by omega)
    have hv := r.short
    rw [explore] at ht
    have hz := List.all_eq_true.mp ht (v (k+1)) (List.mem_range'_1.mpr ⟨hl,by omega⟩)
    have hx := ih (k+1) (by omega) (b ||| update (mask ts) (v (k+1)) (history v 0 k))
      (by
        intro i hi hin
        rw [Nat.testBit_or,hc' i (by omega) hin,update_clear h hp r hc (by omega) hi hin,Bool.false_or])
    rw [history,Nat.zero_add,r.start,Nat.sub_zero] at hx
    simp [hx,hc' (k+1) (by omega) (by omega)] at hz

def branch (n bits x y : ℕ) := explore n bits (n-2) (update bits y [x,0]) [y,x,0]

include h hp in
theorem by_branches (hb : Before n) (hn : 2 ≤ n) {bits : ℕ} (hm : mask ts = bits)
    (he : ∀ x y, 0 < x → x ≤ tip n 1 → x < y → y ≤ tip n 2 →
      branch n bits x y = true) : ShortExclusion n := by
  intro q a v r hc
  have hh (i : ℕ) (hi : i ≤ n) : v i ≤ tip n i := by
    have hu := r.distance hc hb i (n-i) (by omega)
    rw [Nat.add_sub_of_le hi] at hu
    have := r.short
    unfold tip
    omega
  have h₀ := r.rise 0 1 (by decide) (by omega)
  rw [r.start] at h₀
  have ht := he _ _ h₀ (hh 1 (by omega)) (r.rise 1 2 (by decide) hn) (hh 2 hn)
  have hz := explore_false h hp r hc hb (n-2) 2 (by omega)
    (update (mask ts) (v 2) (history v 0 1))
    (fun _ hi hin => update_clear h hp r hc (by decide) hi hin)
  simp only [history,r.start,Nat.zero_add,Nat.sub_zero,hm] at hz
  exact Bool.false_ne_true (hz.symm.trans ht)

end Rudin.Elliptic.Row.Extension
