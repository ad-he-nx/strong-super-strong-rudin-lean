module

public import Pivot.SmallElevenTurn

@[expose] public section

/-!
Arithmetic of an eleven-mark block in either orientation. The direction
is explicit. Equations for the reflected case use addition in ℕ, so
there is no hidden truncation when a negative step is intended.
-/
set_option autoImplicit false
noncomputable section
namespace RudinWindow
open RudinsConjecture

def direction11 (rev : Bool) (q : ℕ) : ℤ := if rev then -(q:ℤ) else (q:ℤ)

structure Turn11 (rev : Bool) (q b : ℕ) (s : Fin 11 → ℕ) : Prop where
  good : IsNontrivial q b
  mono : StrictMono s
  zero : s 0 = 0
  tight : ∀ i : Fin 11, 0 < i.val → 0 < s i ∧ s i ≤ 11*i.val-1
  saving : ∃ l : Fin 11, 4 ≤ l.val ∧ s l+33 ≤ 11*l.val
  hit : ∀ i, ∃ x : ℕ, 0 < x ∧ fit11 rev b (q*s i) (x^2)
  spacing : ∀ i k : Fin 11, i ≤ k → s i + spanNeed (k.val-i.val+1) ≤ s k

namespace TurnLink
variable {K N q a b : ℕ} {rev : Bool} {r : Row K N q a} {j : Fin K}
  {ix : Fin 11 → Fin K} {s : Fin 11 → ℕ} (h : TurnLink r rev j ix b s)
include h

theorem start : ix 0 = j := by
  have i := h.index 0
  have e : (0:Fin 11).val = 0 := rfl
  apply Fin.ext
  cases rev
  · change j.val+(0:Fin 11).val = (ix 0).val at i
    omega
  · change (ix 0).val+(0:Fin 11).val = j.val at i
    omega

theorem zero : s 0 = 0 := by
  have e := h.offset 0
  rw [h.start] at e
  cases rev
  · change r.n j+s 0 = r.n j at e
    omega
  · change r.n j+s 0 = r.n j at e
    omega

theorem mono : StrictMono s := by
  intro i k lt
  have l : i.val < k.val := lt
  have x := h.index i
  have y := h.index k
  have u := h.offset i
  have v := h.offset k
  cases rev
  · change j.val+i.val = (ix i).val at x
    change j.val+k.val = (ix k).val at y
    change r.n j+s i = r.n (ix i) at u
    change r.n j+s k = r.n (ix k) at v
    have inc := r.mono (show (ix i).val < (ix k).val by omega)
    omega
  · change (ix i).val+i.val = j.val at x
    change (ix k).val+k.val = j.val at y
    change r.n (ix i)+s i = r.n j at u
    change r.n (ix k)+s k = r.n j at v
    have inc := r.mono (show (ix k).val < (ix i).val by omega)
    omega

theorem tight (i : Fin 11) (pos : 0 < i.val) :
    0 < s i ∧ s i ≤ 11*i.val-1 := by
  have inc := h.mono (show (0:Fin 11) < i from pos)
  rw [h.zero] at inc
  have x := h.index i
  have u := h.offset i
  have p := h.peak
  cases rev
  · change j.val+i.val = (ix i).val at x
    change r.n j+s i = r.n (ix i) at u
    change Peak11 r j at p
    have strict := p.last (ix i) (show j.val < (ix i).val by omega)
    omega
  · change (ix i).val+i.val = j.val at x
    change r.n (ix i)+s i = r.n j at u
    change Trough11 r j at p
    have strict := p.first (ix i) (show (ix i).val < j.val by omega)
    omega

theorem value (i : Fin 11) : fit11 rev b (q*s i) (q*r.n (ix i)+a) := by
  have e := h.offset i
  cases rev
  · change r.n j+s i = r.n (ix i) at e
    change b+q*s i = q*r.n (ix i)+a
    rw [h.anchor_eq, ← e]
    ring
  · change r.n (ix i)+s i = r.n j at e
    change q*r.n (ix i)+a+q*s i = b
    rw [h.anchor_eq, ← e]
    ring

theorem signed_value (i : Fin 11) :
    ((q*r.n (ix i)+a:ℕ):ℤ) = (b:ℤ)+(s i:ℤ)*direction11 rev q := by
  have hval := h.value i
  cases rev
  · change b + q*s i = q*r.n (ix i)+a at hval
    rw [← hval]
    change ((b + q*s i:ℕ):ℤ) = (b:ℤ)+(s i:ℤ)*q
    push_cast
    ring
  · change q*r.n (ix i)+a+q*s i = b at hval
    rw [← hval]
    change ((q*r.n (ix i)+a:ℕ):ℤ) =
      ((q*r.n (ix i)+a+q*s i:ℕ):ℤ)+(s i:ℤ)*(-(q:ℤ))
    push_cast
    ring

theorem spacing (i k : Fin 11) (le : i ≤ k) :
    s i + spanNeed (k.val-i.val+1) ≤ s k := by
  have many := r.many
  have l : i.val ≤ k.val := le
  have x := h.index i
  have y := h.index k
  have u := h.offset i
  have v := h.offset k
  cases rev
  · change j.val+i.val = (ix i).val at x
    change j.val+k.val = (ix k).val at y
    change r.n j+s i = r.n (ix i) at u
    change r.n j+s k = r.n (ix k) at v
    have eq : (ix k).val-(ix i).val+1 = k.val-i.val+1 := by omega
    have gap := r.block11 (ix i) (ix k) (show (ix i).val ≤ (ix k).val by omega) (by omega)
    rw [eq] at gap
    omega
  · change (ix i).val+i.val = j.val at x
    change (ix k).val+k.val = j.val at y
    change r.n (ix i)+s i = r.n j at u
    change r.n (ix k)+s k = r.n j at v
    have eq : (ix i).val-(ix k).val+1 = k.val-i.val+1 := by omega
    have gap := r.block11 (ix k) (ix i) (show (ix k).val ≤ (ix i).val by omega) (by omega)
    rw [eq] at gap
    omega

theorem profile : Turn11 rev q b s := by
  refine ⟨by rw [h.anchor_eq]; exact r.shifted11 _, h.mono, h.zero, h.tight, ?_, ?_, h.spacing⟩
  · obtain ⟨l,_,pos,save⟩ := h.middle
    have large := (h.tight l pos).1
    exact ⟨l,by omega,save⟩
  · intro i
    obtain ⟨x,hx⟩ := IsSquare.exists_sq _ (r.hit (ix i))
    have v := h.value i
    rw [hx] at v
    have pos : 0 < x := by
      by_contra! small
      rw [show x=0 by omega, pow_two, zero_mul] at hx
      have := r.good.2.1
      omega
    exact ⟨x,pos,v⟩

end TurnLink

private theorem factor_gap11 {x y d : ℕ} (pos : 0 < d) (eq : x^2+d = y^2) : x+y ≤ d := by
  have lt : x < y := by
    by_contra! le
    have sq := Nat.pow_le_pow_left le 2
    omega
  have step := Nat.mul_le_mul_right (x+y) (show x+1 ≤ y from lt)
  nlinarith only [step, eq]

namespace Turn11
variable {rev : Bool} {q b : ℕ} {s : Fin 11 → ℕ} (p : Turn11 rev q b s)
include p

theorem signed_hit (i : Fin 11) :
    ∃ x : ℤ, 0 < x ∧ x^2 = (b:ℤ)+(s i:ℤ)*direction11 rev q := by
  obtain ⟨x,hx,e⟩ := p.hit i
  refine ⟨x,by exact_mod_cast hx,?_⟩
  cases rev
  · change b+q*s i = x^2 at e
    change (x:ℤ)^2 = (b:ℤ)+(s i:ℤ)*q
    rw [mul_comm]
    exact_mod_cast e.symm
  · change x^2+q*s i = b at e
    have f : (x:ℤ)^2+(q:ℤ)*s i = b := by exact_mod_cast e
    change (x:ℤ)^2 = (b:ℤ)+(s i:ℤ)*(-(q:ℤ))
    linarith only [f]

theorem prefix_bound (i : Fin 11) : spanNeed (i.val+1) ≤ s i := by
  have h := p.spacing 0 i (show (0:Fin 11).val ≤ i.val from Nat.zero_le _)
  rw [p.zero, zero_add, show (0:Fin 11).val = 0 from rfl, Nat.sub_zero] at h
  exact h

theorem suffix (i : Fin 11) : s i + spanNeed (11-i.val) ≤ s 10 := by
  have val : (10:Fin 11).val = 10 := rfl
  have h := p.spacing i 10 (show i.val ≤ (10:Fin 11).val by omega)
  rw [show (10:Fin 11).val-i.val+1 = 11-i.val by omega] at h
  exact h

theorem span : 40 ≤ s 10 ∧ s 10 ≤ 109 :=
  ⟨p.prefix_bound 10, (p.tight 10 (by decide)).2⟩

theorem small_start (bits : q < 2^3200) : b < 2^6408 := by
  obtain ⟨x,_,hx⟩ := p.hit 0
  obtain ⟨y,y0,hy⟩ := p.hit 1
  rw [p.zero, mul_zero] at hx
  have b0 : b = x^2 := by
    cases rev
    · change b+0 = x^2 at hx
      omega
    · change x^2+0 = b at hx
      omega
  have lo := p.tight 1 (by decide)
  have pos : 0 < q := p.good.1
  have d := Nat.mul_pos pos lo.1
  have step : x+y ≤ q*s 1 := by
    rw [b0] at hy
    cases rev
    · exact factor_gap11 d hy
    · rw [Nat.add_comm x y]
      exact factor_gap11 d hy
  have total : q*s 1 ≤ 2^3200*2^4 :=
    Nat.mul_le_mul bits.le (le_trans lo.2 (by decide))
  have xp : x < 2^3200*2^4 := (show x < x+y by omega).trans_le (step.trans total)
  rw [b0]
  have cap := Nat.pow_lt_pow_left xp (by decide : 2 ≠ 0)
  exact cap.trans_le (show ((2:ℕ)^3200 * 2^4)^2 ≤ 2^6408 by decide +kernel)

end Turn11
end RudinWindow
