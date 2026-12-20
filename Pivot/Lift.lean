module

public import Pivot.Local
public import OAI.NumberTheory.Beal.Cyclic.Shape

@[expose] public section
set_option autoImplicit false

noncomputable section
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Beal.Cyclic.Fiber
open Real
open scoped Classical
namespace RudinPivot


structure Tri where
  u : Qbar
  v : Qbar
  t : Qbar

namespace Tri

structure Good (z : Tri) : Prop where
  hu : z.u ≠ 0
  hv : z.v ≠ 0
  ht : z.t ≠ 0
  sum : z.u + z.v + z.t = 0

def rot (z : Tri) : Fin 3 → Tri
  | 0 => z
  | 1 => ⟨z.v,z.t,z.u⟩
  | 2 => ⟨z.t,z.u,z.v⟩

def map (σ : Qbar →+* Qbar) (z : Tri) : Tri := ⟨σ z.u,σ z.v,σ z.t⟩

variable {z : Tri}

lemma Good.rot (h : z.Good) (k : Fin 3) : (z.rot k).Good := by
  obtain rfl|rfl|rfl : k=0 ∨ k=1 ∨ k=2 := by omega
  · exact h
  · exact ⟨h.hv,h.ht,h.hu,rotateSum h.sum⟩
  · exact ⟨h.ht,h.hu,h.hv,rotateSum (rotateSum h.sum)⟩

lemma mapRot (σ : Qbar →+* Qbar) (z : Tri) (k : Fin 3) :
    map σ (z.rot k) = (map σ z).rot k := by
  obtain rfl|rfl|rfl : k=0 ∨ k=1 ∨ k=2 := by omega
  all_goals rfl

lemma Good.ne (h : z.Good) : z.u ≠ -z.v := by
  intro hu
  have t := h.sum
  rw [hu,neg_add_cancel,zero_add] at t
  exact h.ht t

def Arch (σ : Qbar →+* ℂ) (H : ℝ) (z : Tri) : Prop :=
  ‖σ z.u‖ ≤ H^3 * ‖σ z.v‖ ∧ ‖σ z.u‖ ≤ H^3 * ‖σ z.t‖ ∧
  ‖σ z.v‖ ≤ H^3 * ‖σ z.u‖ ∧ ‖σ z.v‖ ≤ H^3 * ‖σ z.t‖

/-- Two lifts in each order. The sixth powers fix their common scale. -/
structure Lift (z : Tri) where
  a : Bool → Qbar
  b : Qbar
  ha : ∀ i, (a i)^6 = z.u^2 / (z.v * z.t)
  hb : b^6 = -z.v^2 / (z.u * z.t)
  ratio : ∀ i, (a i / b)^2 = z.u / -z.v
  mate : a false = -a true

lemma mkLift (h : z.Good) : Nonempty (Lift z) := by
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq (z.u / -z.v) (show 0 < 2 by decide)
  obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq (-z.v^2 / (z.u * z.t)) (show 0 < 6 by decide)
  have bn : b ≠ 0 := by
    intro hh
    have t := div_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 h.hv)) (mul_ne_zero h.hu h.ht)
    exact t (by rw [← hb,hh]; norm_num)
  have ha : (r*b)^6 = z.u^2 / (z.v*z.t) := by
    rw [mul_pow,hb,show r^6 = (r^2)^3 by ring,hr]
    have hu := h.hu
    have hv := h.hv
    have ht := h.ht
    field_simp
  refine ⟨⟨fun i => bif i then r*b else -(r*b), b, ?_, hb, ?_, rfl⟩⟩
  · rintro (_|_) <;> simp [show (-(r*b))^6=(r*b)^6 by ring,ha]
  · rintro (_|_) <;> simp [neg_div,mul_div_cancel_right₀ _ bn,hr]

variable {p : Nat.Primes}

lemma liftPad {a b x y t : Ext p} (hx : x ≠ 0) (hy : y ≠ 0)
    (ht : t ≠ 0) (sum : x+y+t=0) (ha : a^6=x^2/(y*t)) (hb : b^6= -y^2/(x*t)) :
    Shape.square.padMin a b = -spread p x y t / 6 := by
  have vx := vExact_padVal hx
  have vy := vExact_padVal hy
  have vt := vExact_padVal ht
  have va := (vx.pow 2).div (vy.mul vt)
  have vb := (vy.pow 2).neg.div (vx.mul vt)
  rw [← ha] at va
  rw [← hb] at vb
  have ea := (va.of_pow (by decide)).padVal
  have eb := (vb.of_pow (by decide)).padVal
  simp only [Shape.padMin, Shape.n, spread, width, triLow hx hy ht sum, ea, eb]
  push_cast
  rw [div_self (by norm_num : (2:ℝ) ≠ 0),one_mul]
  rcases le_total (padVal x) (padVal y) with le|le
  · rw [min_eq_left le, min_eq_left (by linarith)]
    ring
  · rw [min_eq_right le, min_eq_right (by linarith)]
    ring

lemma Lift.pad (h : z.Good) (σ : Qbar →+* Ext p) (r : Lift z) (i : Bool) :
    Shape.square.padMin (σ (r.a i)) (σ r.b) = -spread p (σ z.u) (σ z.v) (σ z.t) / 6 := by
  apply liftPad ((map_ne_zero σ).mpr h.hu) ((map_ne_zero σ).mpr h.hv) ((map_ne_zero σ).mpr h.ht)
  · simpa only [map_add,map_zero] using congrArg σ h.sum
  · rw [← map_pow,r.ha,map_div₀,map_mul,map_pow]
  · rw [← map_pow,r.hb,map_div₀,map_neg,map_mul,map_pow]

lemma Lift.arch (h : z.Good) {σ : Qbar →+* ℂ} {H : ℝ} (hH : 0 < H)
    (ar : z.Arch σ H) (r : Lift z) (i : Bool) :
    log (‖σ (r.a i)‖ ^ ((2:ℝ)/Shape.square.n) +
      ‖σ r.b‖ ^ ((2:ℝ)/Shape.square.n)) ≤ log (2*H) := by
  have step {x y t : Qbar} (ny : y ≠ 0) (nt : t ≠ 0)
      (e : ‖σ x‖ ≤ H^3 * ‖σ y‖) (f : ‖σ x‖ ≤ H^3 * ‖σ t‖) :
      ‖σ x‖^2 / (‖σ y‖ * ‖σ t‖) ≤ H^6 := by
    apply (div_le_iff₀ (mul_pos (norm_pos_iff.mpr ((map_ne_zero σ).mpr ny))
      (norm_pos_iff.mpr ((map_ne_zero σ).mpr nt)))).mpr
    rw [sq]
    refine (mul_le_mul e f (norm_nonneg _) (by positivity)).trans ?_
    exact le_of_eq (by ring)
  have ua : ‖σ (r.a i)‖ ≤ H := by
    apply le_of_pow_le_pow_left₀ (by decide : (6:ℕ) ≠ 0) (by positivity : 0 ≤ H)
    rw [← norm_pow, ← map_pow, r.ha, map_div₀, map_pow, map_mul, norm_div, norm_pow, norm_mul]
    exact step h.hv h.ht ar.1 ar.2.1
  have ub : ‖σ r.b‖ ≤ H := by
    apply le_of_pow_le_pow_left₀ (by decide : (6:ℕ) ≠ 0) (by positivity : 0 ≤ H)
    rw [← norm_pow, ← map_pow, r.hb, map_div₀, map_neg, map_pow, map_mul, norm_div,
      norm_neg, norm_pow, norm_mul]
    exact step h.hu h.ht ar.2.2.1 ar.2.2.2
  have nb : r.b ≠ 0 := by
    intro h'
    have e := r.hb
    have ne := div_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 h.hv)) (mul_ne_zero h.hu h.ht)
    exact ne (by rw [← e,h']; norm_num)
  have pb := norm_pos_iff.mpr ((map_ne_zero σ).mpr nb)
  rw [show (2:ℝ)/Shape.square.n=1 by norm_num [Shape.n], Real.rpow_one, Real.rpow_one]
  exact Real.log_le_log (by positivity) (by linarith)

end Tri
end RudinPivot
