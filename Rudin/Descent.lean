/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Classes
public import Mathlib.Tactic.LinearCombination

@[expose] public section


/-! No nonzero rational square can remain square after adding both 1 and
k², for k = 3 or 5. We descend directly on a positive integer denominator.
All computations take place in the natural numbers. -/
namespace Rudin.Descent

def Twin (k a b : ℕ) : Prop :=
  IsSquare (a^2+b^2) ∧ IsSquare (a^2+k^2*b^2)

variable {a b k A B : ℕ}

theorem Twin.transport (h : Twin k a b) (hb : 0 < b) (he : a*B = A*b) :
    Twin k A B := by
  obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := h
  have he' := congrArg (fun x : ℕ => x^2) he
  constructor
  · apply cancel_sq hb
    refine ⟨u*B, ?_⟩
    linear_combination B^2 * hu - he'
  · apply cancel_sq hb
    refine ⟨v*B, ?_⟩
    linear_combination B^2 * hv - he'

theorem Twin.swap (h : Twin k a b) : Twin k (k*b) a := by
  obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := h
  exact ⟨⟨v, by rw [← hv]; ring⟩, ⟨k*u, by linear_combination k^2 * hu⟩⟩

/-- If F divides kH² then one of F/H and kH/F has a representation
with denominator at most √H. Both preserve the pair of square conditions. -/
theorem smaller {F H : ℕ} (h : Twin k F H) (hk : 0 < k) (hf : 0 < F)
    (hh : 0 < H) (hl : H < B^2) (hd : F ∣ k*H^2) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ y < B ∧ Twin k x y := by
  obtain ⟨g,a,b,hg,hc,ha,hb⟩ := Nat.exists_coprime' (Nat.gcd_pos_of_pos_left H hf)
  have ha' : 0 < a := Nat.pos_of_ne_zero fun he => by simp [he] at ha; omega
  have hb' : 0 < b := Nat.pos_of_ne_zero fun he => by simp [he] at hb; omega
  have ht := h.transport hh (show F*b = a*H by rw [ha,hb]; ring)
  by_cases hlt : b < B
  · exact ⟨a,b,ha',hb',hlt,ht⟩
  have hlt' : g < B := by
    by_contra! h'
    have := Nat.mul_le_mul (le_of_not_gt hlt) h'
    rw [sq] at hl
    omega
  have hdiv : a ∣ k*g := by
    apply (hc.pow_right 2).dvd_of_dvd_mul_right
    rw [ha,hb,show k*(b*g)^2 = (k*g*b^2)*g by ring] at hd
    exact (Nat.mul_dvd_mul_iff_right hg).mp hd
  obtain ⟨c,hc'⟩ := hdiv
  have hp : 0 < c := Nat.pos_of_ne_zero fun he => by
    rw [he,mul_zero] at hc'
    exact (Nat.mul_pos hk hg).ne hc'.symm
  refine ⟨b*c,g,by positivity,hg,hlt',ht.swap.transport ha' ?_⟩
  calc
    _ = b*(k*g) := by ring
    _ = _ := by rw [hc']; ring

set_option maxHeartbeats 1400000 in
/-- Translate the second squareclass by the rational point with coordinate k.
The product of the two sign choices is k times a square. -/
theorem translate {r s u t e z H : ℕ} (hk : 0 < k) (hs : 0 < s) (hh : 0 < H)
    (hz : e*(k+1) = z^2) (hr : r^2 = H+s^2)
    (hu : k*r^2+s^2 = e*u^2) (ht : k*r^2+k^2*s^2 = k*e*t^2)
    (hl : H < B^2) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ y < B ∧ Twin k x y := by
  have ht' : r^2+k*s^2 = e*t^2 := Nat.eq_of_mul_eq_mul_left hk (by
    convert ht using 1 <;> ring)
  have h₁ : (e*u*t)^2 = (k*r^2+s^2)*(r^2+k*s^2) := by rw [hu,ht']; ring
  have h₂ : (e*u*t)^2 = k*H^2+((k+1)*r*s)^2 := by
    rw [h₁]
    rw [mul_pow ((k+1)*r) s, mul_pow (k+1) r,hr]; ring
  have hr' : 0 < r := Nat.pos_of_ne_zero fun h => by simp [h] at hr; omega
  let F := e*u*t + (k+1)*r*s
  have hf : 0 < F := by unfold F; positivity
  have hd : F ∣ k*H^2 := by
    have le : (k+1)*r*s ≤ e*u*t := by
      by_contra! h
      have := Nat.pow_lt_pow_left h (by decide : 2 ≠ 0)
      omega
    obtain ⟨w,hw⟩ := Nat.exists_eq_add_of_le le
    refine ⟨w, ?_⟩
    unfold F
    rw [hw] at h₂ ⊢
    linarith
  apply smaller (F:=F) _ hk hf hh hl hd
  have h₃ : (r*t+s*u)^2 * z^2 =
      (k+1)*(r^2*(r^2+k*s^2)+s^2*(k*r^2+s^2)+2*r*s*(e*u*t)) := by
    rw [← hz,ht',hu]; ring
  have h₄ : (r*u+s*t)^2 * z^2 =
      (k+1)*(r^2*(k*r^2+s^2)+s^2*(r^2+k*s^2)+2*r*s*(e*u*t)) := by
    rw [← hz,ht',hu]; ring
  have gap : H^2+2*r^2*s^2 = r^4+s^4 := by
    rw [show r^4 = (r^2)^2 by ring,hr]; ring
  constructor
  · refine ⟨(r*t+s*u)*z, ?_⟩
    unfold F
    linarith only [h₃,h₁,gap]
  · refine ⟨(r*u+s*t)*z, ?_⟩
    unfold F
    linarith only [h₄,h₁,congrArg (fun x => k^2*x) gap]

end Rudin.Descent
