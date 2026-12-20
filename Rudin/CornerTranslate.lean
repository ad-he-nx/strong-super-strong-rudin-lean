/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.CornerSieve
public import Mathlib.Tactic.LinearCombination

@[expose] public section


namespace Rudin.Corners
open Descent

def Twin (i j a b : ℕ) : Prop :=
  IsSquare (a^2+i^2*b^2) ∧ IsSquare (a^2+j^2*b^2)

variable {a b i j A B : ℕ}

theorem Twin.transport (h : Twin i j a b) (hb : 0 < b) (he : a*B = A*b) :
    Twin i j A B := by
  obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := h
  have he' := congrArg (fun x : ℕ => x^2) he
  constructor
  · apply cancel_sq hb
    refine ⟨u*B, ?_⟩
    linear_combination B^2 * hu - he'
  · apply cancel_sq hb
    refine ⟨v*B, ?_⟩
    linear_combination B^2 * hv - he'

theorem Twin.swap (h : Twin i j a b) : Twin i j (i*j*b) a := by
  obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := h
  exact ⟨⟨i*v, by linear_combination i^2 * hv⟩, ⟨j*u, by linear_combination j^2 * hu⟩⟩

/-- If F divides ijH² then one of F/H and ijH/F has a representation
with denominator at most √H. Both preserve the pair of square conditions. -/
theorem smaller {F H : ℕ} (h : Twin i j F H) (hk : 0 < i*j) (hf : 0 < F)
    (hh : 0 < H) (hl : H < B^2) (hd : F ∣ i*j*H^2) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ y < B ∧ Twin i j x y := by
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
  have hdiv : a ∣ i*j*g := by
    apply (hc.pow_right 2).dvd_of_dvd_mul_right
    rw [ha,hb,show i*j*(b*g)^2 = (i*j*g*b^2)*g by ring] at hd
    exact (Nat.mul_dvd_mul_iff_right hg).mp hd
  obtain ⟨c,hc'⟩ := hdiv
  have hp : 0 < c := Nat.pos_of_ne_zero fun he => by
    rw [he,mul_zero] at hc'
    exact (Nat.mul_pos hk hg).ne hc'.symm
  refine ⟨b*c,g,by positivity,hg,hlt',ht.swap.transport ha' ?_⟩
  calc
    _ = b*(i*j*g) := by ring
    _ = _ := by rw [hc']; ring


set_option maxHeartbeats 1500000 in
theorem translate {r s u t e z H : ℕ} (hi : 0 < i) (hj : 0 < j) (hs : 0 < s) (hh : 0 < H)
    (hz : e*(i+j) = z^2) (hr : r^2 = H+s^2)
    (hu : j*r^2+i*s^2 = e*u^2) (ht : i*r^2+j*s^2 = e*t^2)
    (hl : H < B^2) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ y < B ∧ Twin i j x y := by
  have h₁ : (e*u*t)^2 = (j*r^2+i*s^2)*(i*r^2+j*s^2) := by rw [hu,ht]; ring
  have h₂ : (e*u*t)^2 = i*j*H^2+((i+j)*r*s)^2 := by
    rw [h₁]
    rw [mul_pow ((i+j)*r) s, mul_pow (i+j) r,hr]; ring
  have hr' : 0 < r := Nat.pos_of_ne_zero fun h => by simp [h] at hr; omega
  let F := e*u*t + (i+j)*r*s
  have hf : 0 < F := by unfold F; positivity
  have hd : F ∣ i*j*H^2 := by
    have le : (i+j)*r*s ≤ e*u*t := by
      by_contra! h
      have := Nat.pow_lt_pow_left h (by decide : 2 ≠ 0)
      omega
    obtain ⟨w,hw⟩ := Nat.exists_eq_add_of_le le
    refine ⟨w, ?_⟩
    unfold F
    rw [hw] at h₂ ⊢
    linarith
  apply smaller (F:=F) _ (mul_pos hi hj) hf hh hl hd
  have h₃ : (r*t+s*u)^2 * z^2 =
      (i+j)*(r^2*(i*r^2+j*s^2)+s^2*(j*r^2+i*s^2)+2*r*s*(e*u*t)) := by
    rw [← hz,ht,hu]; ring
  have h₄ : (r*u+s*t)^2 * z^2 =
      (i+j)*(r^2*(j*r^2+i*s^2)+s^2*(i*r^2+j*s^2)+2*r*s*(e*u*t)) := by
    rw [← hz,ht,hu]; ring
  have gap : H^2+2*r^2*s^2 = r^4+s^4 := by
    rw [show r^4 = (r^2)^2 by ring,hr]; ring
  constructor
  · refine ⟨(r*t+s*u)*z, ?_⟩
    unfold F
    linarith only [h₃,h₁,congrArg (fun x => i^2*x) gap]
  · refine ⟨(r*u+s*t)*z, ?_⟩
    unfold F
    linarith only [h₄,h₁,congrArg (fun x => j^2*x) gap]

end Rudin.Corners
