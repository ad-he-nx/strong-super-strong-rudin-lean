/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Rows

@[expose] public section


namespace Rudin

def Before (n : ℕ) := ∀ j, 4 ≤ j → j < n → ShortExclusion j

theorem Before.extend {n : ℕ} (h : Before n) (he : ShortExclusion n) : Before (n+1) := by
  intro j hj hl
  rcases Nat.lt_succ_iff.mp hl |>.eq_or_lt with rfl|hh
  · exact he
  · exact h j hj hh

def spacing (n k : ℕ) := if 4 ≤ k ∧ k < n then pos k+1 else k

variable {n : ℕ} {a q : ℤ} {v : ℕ → ℕ}

theorem Chain.distance (h : Chain n q a v) (i k : ℕ) (hl : i+k ≤ n) : v i + k ≤ v (i+k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have := h.rise (i+k) (i+(k+1)) (by omega) hl
    have := ih (by omega)
    omega

theorem Rival.distance (r : Rival n q a v) (hc : Capped n q a v) (h : Before n)
    (i k : ℕ) (hl : i+k ≤ n) : v i + spacing n k ≤ v (i+k) := by
  rw [spacing]
  split
  next hk =>
    let w := fun j => v (i+j)-v i
    have hq : 0 < q := by have := r.step; omega
    have ha := r.positive
    have he (j : ℕ) (hj : j ≤ k) : v i ≤ v (i+j) := r.le (by omega) (by omega)
    by_contra! hlt
    have r' : Rival k q (q*v i+a) w := by
      refine ⟨⟨by simp [w],?_,?_⟩,hk.1,r.step,by positivity,?_,r.other,?_⟩
      · intro j l hj hj'
        have := he j (by omega)
        have := r.rise (i+j) (i+l) (by omega) (by omega)
        unfold w; omega
      · intro j hj
        unfold w
        rw [Nat.cast_sub (he j hj),show q*((v (i+j):ℤ)-v i)+(q*v i+a)=q*v (i+j)+a by ring]
        exact r.hit _ (by omega)
      · obtain ⟨x,y,hxy⟩ := r.primitive
        exact ⟨x,y-x*v i,by linarith⟩
      · unfold w; omega
    apply h k hk.1 hk.2 r'
    intro j hj
    have := r.le hl le_rfl
    have := he k le_rfl
    unfold w at hj
    have hl' : v i+j ≤ v n := by omega
    have hh := hc hl'
    rw [Nat.cast_add,show (q:ℝ)*(v i+j)+a=q*j+((q:ℝ)*v i+a) by ring] at hh
    push_cast
    exact hh
  next => exact r.toChain.distance i k hl

end Rudin
