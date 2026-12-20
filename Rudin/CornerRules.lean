/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.CornerDescent
public import Rudin.Quartets

@[expose] public section


namespace Rudin.Corners

set_option maxHeartbeats 1500000 in
theorem no_symmetric_nat {i j w x y z d : ℕ} (hij : (i,j) ∈ pairs) (hd : 0 < d)
    (hx : x^2 = w^2+i*d) (hy : y^2 = w^2+j*d) (hz : z^2 = x^2+j*d) : False := by
  obtain ⟨hi,_,hij',_⟩ := side_bounds hij
  have hwx : w < x := by nlinarith
  have hxy : x < y := by nlinarith [Nat.mul_lt_mul_of_pos_right hij' hd]
  have hyz : y < z := by nlinarith
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le hwx.le
  let p := x+w
  let s := z+y
  have hr' : 0 < r := by omega
  have hp : 0 < p := by unfold p; omega
  have hps : p < s := by unfold p s; omega
  have hs : 0 < s := by omega
  have hprd : p*r = i*d := by unfold p; rw [hr] at hx ⊢; linarith
  obtain ⟨A,hA⟩ := Nat.exists_eq_add_of_le (Nat.pow_le_pow_left hps.le 2)
  have ha : 0 < A := by nlinarith
  have hcross : i*A*(s^2+r^2) = 2*s*r*(2*j*p*s) + 2*(i*A)*r^2 := by
    have h₁ : s^2*(2*(z^2+y^2)) = s^4+(i*d)^2 := by
      have hh : z^2 = y^2+i*d := by omega
      unfold s
      have hhh : z^4 = (y^2+i*d)^2 := by rw [← hh]; ring
      have hh4 : z^2*y^2 = (y^2+i*d)*y^2 := by rw [hh]
      linarith only [hhh,hh4]
    have h₂ : p^2+r^2+4*j*d = 2*(z^2+y^2) := by
      unfold p
      rw [hr] at hx hz ⊢
      linarith
    have h₄ : (p^2+A)*r^2 = s^2*r^2 := by rw [← hA]
    have h₅ : (p^2+A)*s^2 = s^4 := by rw [← hA]; ring
    rw [← h₂,←hprd] at h₁
    linarith only [congrArg (fun x => i*x) h₁,congrArg (fun x => i*x) h₄,
      congrArg (fun x => i*x) h₅,congrArg (fun x => j*s^2*x) hprd]
  have hU : A^2+(2*p*s)^2 = (s^2+p^2)^2 := by rw [show (2*p*s)^2 = 4*p^2*s^2 by ring,hA]; ring
  have hV : (i*A*(2*s*r))^2 + j^2*(2*p*s*(2*s*r))^2 = (i*A*(s^2+r^2))^2 := by
    have h₁ : i*A*s^2 = 2*s*r*(2*j*p*s)+i*A*r^2 := by linarith
    have h₂ : (i*A*(2*s*r))^2 = 4*(i*A*s^2)*(i*A*r^2) := by ring
    rw [h₂,h₁,hcross]; ring
  apply no_twin hij (by positivity : 0 < i*A*(2*s*r)) (by positivity : 0 < 2*p*s*(2*s*r))
  exact ⟨⟨i*(s^2+p^2)*(2*s*r),by linear_combination (i*(2*s*r))^2*hU⟩,
    ⟨i*A*(s^2+r^2),by rw [hV,sq]⟩⟩

theorem no_corner {a d : ℤ} {i j : ℕ} (hij : (i,j) ∈ pairs) (hd : 0 < d)
    (hw : IsSquare a) (hx : IsSquare (a+i*d)) (hy : IsSquare (a+j*d))
    (hz : IsSquare (a+i*d+j*d)) : False := by
  obtain ⟨w,hw'⟩ := hw.exists_sq _
  obtain ⟨x,hx'⟩ := hx.exists_sq _
  obtain ⟨y,hy'⟩ := hy.exists_sq _
  obtain ⟨z,hz'⟩ := hz.exists_sq _
  apply no_symmetric_nat (w:=w.natAbs) (x:=x.natAbs) (y:=y.natAbs)
    (z:=z.natAbs) hij (Int.natAbs_pos.mpr hd.ne')
  all_goals
    apply Int.natCast_inj.mp
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow]
    simp only [Int.natAbs_sq,Int.natAbs_of_nonneg hd.le]
    linarith

end Rudin.Corners

namespace Rudin

def strongerRules : Rules where
  four x y z := decide (z ≠ x+y ∨ (x/x.gcd y,y/x.gcd y) ∉ Corners.pairs)
  five _ _ _ _ := true

theorem corner_admissible {x y z : ℕ} {a q : ℤ} (hq : 0 < q) (hx : 0 < x)
    (h₀ : IsSquare a) (h₁ : IsSquare (a+q*x))
    (h₂ : IsSquare (a+q*y)) (h₃ : IsSquare (a+q*z)) :
    strongerRules.four x y z = true := by
  simp only [strongerRules,decide_eq_true_eq]
  by_cases he : z = x+y
  case neg => exact Or.inl he
  right
  intro hp
  have hg := Nat.gcd_pos_of_pos_left y hx
  have h₄ : ((x/x.gcd y:ℕ):ℤ)*(q*(x.gcd y:ℤ)) = q*x := by
    rw [mul_left_comm,←Nat.cast_mul,Nat.div_mul_cancel (Nat.gcd_dvd_left x y)]
  have h₅ : ((y/x.gcd y:ℕ):ℤ)*(q*(x.gcd y:ℤ)) = q*y := by
    rw [mul_left_comm,←Nat.cast_mul,Nat.div_mul_cancel (Nat.gcd_dvd_right x y)]
  apply Corners.no_corner hp (show 0 < q*(x.gcd y:ℤ) by positivity) h₀
  · rw [h₄]; exact h₁
  · rw [h₅]; exact h₂
  · rw [h₄,h₅,add_assoc,←mul_add,←Nat.cast_add,←he]; exact h₃

variable {n : ℕ} {a q : ℤ} {v : ℕ → ℕ}

theorem Chain.corners_legal (c : Chain n q a v) (hq : 0 < q)
    (l r : ℕ) (hr : r ≤ n) : Legal strongerRules v l r := by
  have hit {x : ℕ} (hx : InBlock v l r x) : IsSquare ((q*(v l:ℤ)+a)+q*x) := by
    obtain ⟨i,hi,hj,rfl⟩ := hx
    rw [Nat.cast_sub (c.le hi (hj.trans hr))]
    convert c.hit i (hj.trans hr) using 1
    ring
  constructor
  · intro w x y z hw hx hy hz hwx hxy hyz
    apply corner_admissible hq (by omega) (hit hw)
    · rw [Nat.cast_sub (by omega)]; convert hit hx using 1; ring
    · rw [Nat.cast_sub (by omega)]; convert hit hy using 1; ring
    · rw [Nat.cast_sub (by omega)]; convert hit hz using 1; ring
  · intros; rfl

theorem Chain.corner_test (c : Chain n q a v) (hq : 0 < q)
    {i j k l : ℕ} (hij : i < j) (hjk : j < k) (hkl : k < l) (hl : l ≤ n) :
    strongerRules.four (v j-v i) (v k-v i) (v l-v i) = true := by
  have mem (x : ℕ) (hx : x ≤ n) : InBlock v 0 n (v x) :=
    ⟨x,by omega,hx,by rw [c.start,Nat.sub_zero]⟩
  exact (c.corners_legal hq 0 n le_rfl).four _ _ _ _
    (mem i (by omega)) (mem j (by omega)) (mem k (by omega)) (mem l hl)
    (c.rise _ _ hij (by omega)) (c.rise _ _ hjk (by omega)) (c.rise _ _ hkl hl)

end Rudin
