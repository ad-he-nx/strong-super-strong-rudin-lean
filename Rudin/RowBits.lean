/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Subspan

@[expose] public section


namespace Rudin.Elliptic.Row

def code (t : Row) := t.x+t.y.choose 2+t.z.choose 3

def bit (t : Row) :=
  if t.x < t.y ∧ t.y < t.z then (1:ℕ) <<< t.code else 0

def mask : List Row → ℕ
  | [] => 0
  | t::ts => t.bit ||| t.rev.bit ||| mask ts

private theorem layer {i j a b r : ℕ} (hi : a < i.choose r) (hj : b < j.choose r)
    (he : a+i.choose (r+1) = b+j.choose (r+1)) : i = j := by
  rcases lt_trichotomy i j with h|h|h
  · have hh := Nat.choose_le_choose (r+1) (show i+1 ≤ j from h)
    rw [Nat.choose_succ_succ'] at hh
    omega
  · exact h
  · have hh := Nat.choose_le_choose (r+1) (show j+1 ≤ i from h)
    rw [Nat.choose_succ_succ'] at hh
    omega

private theorem next {x y z : ℕ} (h : x < y) (h' : y < z) : x+y.choose 2 < z.choose 2 := by
  have hh := Nat.choose_le_choose (1+1) (show y+1 ≤ z from h')
  rw [Nat.choose_succ_succ',Nat.choose_one_right] at hh
  exact lt_of_lt_of_le (Nat.add_lt_add_right h _) hh

theorem bit_sound (u t : Row) (hx : u.x < u.y) (hy : u.y < u.z)
    (h : t.bit.testBit u.code = true) : u = t := by
  rw [bit] at h
  split at h
  next ht =>
    rw [Nat.one_shiftLeft,Nat.testBit_two_pow,decide_eq_true_eq,code,code] at h
    have h₃ : u.z = t.z := layer (next hx hy) (next ht.1 ht.2) h.symm
    rw [←h₃] at h
    have hh := (Nat.add_right_cancel h).symm
    have h₂ : u.y = t.y := layer (r:=1) (by rwa [Nat.choose_one_right])
      (by rw [Nat.choose_one_right];exact ht.1) hh
    rw [h₂] at hh
    have h₁ := Nat.add_right_cancel hh
    cases t; cases u; simp_all
  next => simp at h

theorem mask_sound {u : Row} {ts : List Row} (hx : u.x < u.y) (hy : u.y < u.z)
    (h : (mask ts).testBit u.code = true) : ∃ t ∈ ts, u=t ∨ u=t.rev := by
  induction ts with
  | nil => simp [mask] at h
  | cons t ts ih =>
    rw [mask,Nat.testBit_or,Nat.testBit_or,Bool.or_eq_true,Bool.or_eq_true] at h
    rcases h with (h|h)|h
    · exact ⟨t,List.mem_cons_self,Or.inl (bit_sound _ _ hx hy h)⟩
    · exact ⟨t,List.mem_cons_self,Or.inr (bit_sound _ _ hx hy h)⟩
    · obtain ⟨s,hs,hh⟩ := ih h
      exact ⟨s,List.mem_cons_of_mem _ hs,hh⟩

def good (bits x y z : ℕ) :=
  strongerRules.four x y z && !(bits.testBit (code ⟨x,y,z⟩))

variable {n : ℕ} {a q : ℤ} {v : ℕ → ℕ} {ts : List Row}

theorem good_of_checked (h : Checked n (pos n) ts) (_hp : pos n < 64)
    (r : Rival n q a v) (hc : Capped n q a v)
    {i j k l : ℕ} (hij : i < j) (hjk : j < k) (hkl : k < l) (hl : l ≤ n) :
    good (mask ts) (v j-v i) (v k-v i) (v l-v i) = true := by
  rw [good,Bool.and_eq_true]
  refine ⟨r.corner_test (by have := r.step; omega) hij hjk hkl hl,?_⟩
  apply Bool.eq_true_of_not_eq_false
  intro hh
  have hh' : (mask ts).testBit (row v i j k l).code = true := by simpa [row] using hh
  have h₀ := r.rise i j hij (by omega)
  have h₁ := r.rise j k hjk (by omega)
  have h₂ := r.rise k l hkl hl
  obtain ⟨t,ht,he⟩ := mask_sound (by simp only [row]; omega) (by simp only [row]; omega) hh'
  have hu := h t ht le_rfl r.short r hc hij hjk hkl hl
  exact he.elim hu.1 hu.2

end Rudin.Elliptic.Row
