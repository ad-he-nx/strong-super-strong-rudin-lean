/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.FourAP
public import Rudin.Symmetric
public import Rudin.Bands

@[expose] public section


/-! Three unconditional families of excluded quartets. The normalization
uses the actual square values and works at any offset and dilation. -/
namespace Rudin

theorem no_rectangle {a d : ℤ} {k : ℕ} (hk : k = 2 ∨ k = 3 ∨ k = 5) (hd : 0 < d)
    (hw : IsSquare a) (hx : IsSquare (a+d)) (hy : IsSquare (a+k*d))
    (hz : IsSquare (a+d+k*d)) : False := by
  rcases hk with rfl|hk
  · have := Int.not_four_ap_isSquare (by norm_num; ring) (by norm_num; ring) hw hx hy hz
    omega
  obtain ⟨w,hw'⟩ := hw.exists_sq _
  obtain ⟨x,hx'⟩ := hx.exists_sq _
  obtain ⟨y,hy'⟩ := hy.exists_sq _
  obtain ⟨z,hz'⟩ := hz.exists_sq _
  apply Descent.no_symmetric_nat (w:=w.natAbs) (x:=x.natAbs) (y:=y.natAbs)
    (z:=z.natAbs) hk (Int.natAbs_pos.mpr hd.ne')
  all_goals
    apply Int.natCast_inj.mp
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow]
    simp only [Int.natAbs_sq,Int.natAbs_of_nonneg hd.le]
    linarith

def rectangles : Rules where
  four x y z := decide (z ≠ x+y ∨ (y ≠ 2*x ∧ y ≠ 3*x ∧ y ≠ 5*x))
  five _ _ _ _ := true

theorem admissible {x y z : ℕ} {a q : ℤ} (hq : 0 < q) (hx : 0 < x)
    (h₀ : IsSquare a) (h₁ : IsSquare (a+q*x))
    (h₂ : IsSquare (a+q*y)) (h₃ : IsSquare (a+q*z)) :
    rectangles.four x y z = true := by
  simp only [rectangles,decide_eq_true_eq]
  by_cases he : z = x+y
  case neg => exact Or.inl he
  right
  by_contra hneg
  have h : z = x+y ∧ (y = 2*x ∨ y = 3*x ∨ y = 5*x) := by omega
  obtain ⟨k,hk,hyk⟩ : ∃ k : ℕ, (k = 2 ∨ k = 3 ∨ k = 5) ∧ y = k*x := by
    rcases h.2 with he | he | he
    · exact ⟨2,by decide,he⟩
    · exact ⟨3,by decide,he⟩
    · exact ⟨5,by decide,he⟩
  apply no_rectangle hk (show 0 < q*(x:ℤ) by positivity) h₀ h₁
  · rw [hyk] at h₂
    push_cast at h₂
    convert h₂ using 1
    ring
  · rw [h.1,hyk] at h₃
    push_cast at h₃
    convert h₃ using 1
    ring

variable {n : ℕ} {a q : ℤ} {v : ℕ → ℕ}

theorem Chain.rectangles_legal (c : Chain n q a v) (hq : 0 < q)
    (l r : ℕ) (hr : r ≤ n) : Legal rectangles v l r := by
  have hit {x : ℕ} (hx : InBlock v l r x) : IsSquare ((q*(v l:ℤ)+a)+q*x) := by
    obtain ⟨i,hi,hj,rfl⟩ := hx
    rw [Nat.cast_sub (c.le hi (hj.trans hr))]
    convert c.hit i (hj.trans hr) using 1
    ring
  constructor
  · intro w x y z hw hx hy hz hwx hxy hyz
    apply admissible hq (by omega) (hit hw)
    · rw [Nat.cast_sub (by omega)]; convert hit hx using 1; ring
    · rw [Nat.cast_sub (by omega)]; convert hit hy using 1; ring
    · rw [Nat.cast_sub (by omega)]; convert hit hz using 1; ring
  · intros; rfl

theorem Chain.test (c : Chain n q a v) (hq : 0 < q)
    {i j k l : ℕ} (hij : i < j) (hjk : j < k) (hkl : k < l) (hl : l ≤ n) :
    rectangles.four (v j-v i) (v k-v i) (v l-v i) = true := by
  have mem (x : ℕ) (hx : x ≤ n) : InBlock v 0 n (v x) :=
    ⟨x,by omega,hx,by rw [c.start,Nat.sub_zero]⟩
  exact (c.rectangles_legal hq 0 n le_rfl).four _ _ _ _
    (mem i (by omega)) (mem j (by omega)) (mem k (by omega)) (mem l hl)
    (c.rise _ _ hij (by omega)) (c.rise _ _ hjk (by omega)) (c.rise _ _ hkl hl)

end Rudin
