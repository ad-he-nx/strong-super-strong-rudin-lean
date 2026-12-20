/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.RootTest
public import Rudin.Eleven

@[expose] public section


/-! A least failure at a fixed step has a short first gap. The
difference of its first two roots divides the step times this gap.
These divisors replace the scan of every possible starting root. -/
namespace Rudin
open RudinABC
variable {n : ℕ} {a q : ℤ} {v : ℕ → ℕ}

def firstLimit (n : ℕ) := if n = 4 then 3 else pos n - pos (n-1) - 1

def FirstAt (q : ℤ) (n : ℕ) : Prop :=
  ∀ (k : ℕ), k < n → ∀ (a : ℤ) (v : ℕ → ℕ), ¬ Rival k q a v

theorem Rival.first_gap (r : Rival n q a v) (hf : FirstAt q n) :
    0 < v 1 ∧ v 1 ≤ firstLimit n := by
  have hn := r.many
  have hh := r.rise 0 1 (by decide) (by omega)
  refine ⟨by omega,?_⟩
  have hq : 0 < q := by have := r.step; omega
  by_cases h4 : n = 4
  · subst n
    have hu := r.short
    rw [show pos 4=7 by decide] at hu
    have hp := (r.five_candidates hq hu).2
    rw [show firstLimit 4 = 3 by decide]
    simp [fiveList] at hp
    omega
  rw [firstLimit,ite_eq_right h4]
  let w := fun i => v (i+1)-v 1
  have hu : v n ≤ pos n := r.short
  by_contra! hbad
  have hc : Chain (n-1) q (q*v 1+a) w := by
    refine ⟨by simp [w],?_,?_⟩
    · intro i j hij hj
      have := r.rise (i+1) (j+1) (by omega) (by omega)
      have := r.le (by omega : 1 ≤ i+1) (by omega)
      unfold w
      omega
    · intro i hi
      have hl := r.le (by omega : 1 ≤ i+1) (by omega)
      unfold w
      rw [Nat.cast_sub hl,show q*((v (i+1):ℤ)-v 1)+(q*v 1+a)=q*v (i+1)+a by ring]
      exact r.hit _ (by omega)
  have hp := r.positive
  obtain ⟨x,y,hxy⟩ := r.primitive
  apply hf (n-1) (by omega) _ w
  refine ⟨hc,by omega,r.step,by positivity,⟨x,y-x*v 1,by linarith⟩,r.other,?_⟩
  unfold w
  rw [Nat.sub_add_cancel (by omega)]
  omega

theorem Rival.first_roots {b : ℕ} (r : Rival n q ((b:ℤ)^2) v) :
    ∃ u : ℕ, 0 < u ∧ q.natAbs * v 1 = u*(u+2*b) := by
  obtain ⟨y,hy⟩ := square_as_nat (r.hit 1 (by have := r.many; omega))
  have he : y^2 = q.natAbs*v 1+b^2 := by
    rw [←Int.natAbs_of_nonneg (by have := r.step; omega : 0 ≤ q)] at hy
    exact_mod_cast hy
  have hq : 0 < q.natAbs := by have := r.step; omega
  have hv : 0 < v 1 := by have := r.rise 0 1 (by decide) (by have := r.many; omega); omega
  have hy' : b < y := by nlinarith [Nat.mul_pos hq hv]
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le hy'.le
  exact ⟨u,by omega,by rw [hu] at he; nlinarith only [he]⟩

theorem Rival.first_window (r : Rival n q a v) :
    ∃ k b w, k ≤ n ∧ FirstAt q k ∧ k < slots q.natAbs ∧ 0 < b ∧ b < q.natAbs ∧
      Rival k q ((b:ℤ)^2) w := by
  classical
  have hx : ∃ k, ∃ A u, Rival k q A u := ⟨n,a,v,r⟩
  obtain ⟨A,u,h⟩ := Nat.find_spec hx
  obtain ⟨m,b,w,hm,hl,hb,hb',r'⟩ := h.single_window
  refine ⟨m,b,w,hm.trans (Nat.find_min' hx ⟨a,v,r⟩),?_,hl,hb,hb',r'⟩
  intro j hj a' v' h'
  exact Nat.find_min hx (hj.trans_le hm) ⟨a',v',h'⟩

end Rudin
