/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.ShortSearch

@[expose] public section


namespace Rudin.Elliptic.Row
open Band
variable {n : ℕ} {ts : List Row}

def tip (n k : ℕ) := pos n - spacing n (n-k)

def branch (n bits x y : ℕ) := seek n bits (n-2) [y,x,0]

theorem by_branches (hb : Before n) (h : Checked n (pos n) ts) (hp : pos n < 64)
    (hn : 2 ≤ n) {bits : ℕ} (hm : mask ts = bits)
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
  have hz := seek_false h hp r hc hb (n-2) 2 (by omega)
  simp only [history,r.start,Nat.zero_add,Nat.sub_zero,hm] at hz
  exact Bool.false_ne_true (hz.symm.trans ht)

end Rudin.Elliptic.Row
