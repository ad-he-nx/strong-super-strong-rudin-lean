/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Branches

@[expose] public section


/-! Pack the set of forbidden final offsets after each pair of earlier offsets
into a single block of 64 bits. -/
namespace Rudin.Elliptic.Row
namespace Extension

def offset (x y : ℕ) := 64*(x+y.choose 2)
def index (t : Row) := offset t.x t.y + t.z

def bit (t : Row) :=
  if t.x < t.y ∧ t.y < t.z ∧ t.z < 64 then (1:ℕ) <<< index t else 0

def mask : List Row → ℕ
  | [] => 0
  | t::ts => bit t ||| bit t.rev ||| mask ts

private theorem layer' {i j a b : ℕ} (hi : a < i) (hj : b < j)
    (he : a+i.choose 2 = b+j.choose 2) : i ≤ j := by
  by_contra! h
  have hh := Nat.choose_le_choose (1+1) (show j+1 ≤ i from h)
  rw [Nat.choose_succ_succ',Nat.choose_one_right] at hh
  norm_num only at hh
  omega

theorem bit_sound (u t : Row) (hx : u.x < u.y) (hz : u.z < 64)
    (h : (bit t).testBit (index u) = true) : u = t := by
  rw [bit] at h
  split at h
  next ht =>
    rw [Nat.one_shiftLeft,Nat.testBit_two_pow,decide_eq_true_eq,index,index,offset,offset] at h
    have hh : u.x+u.y.choose 2 = t.x+t.y.choose 2 := by omega
    have hy := le_antisymm (layer' hx ht.1 hh) (layer' ht.1 hx hh.symm)
    rw [hy] at hh
    have h₁ := Nat.add_right_cancel hh
    have h₃ : u.z = t.z := by omega
    cases t; cases u; simp_all
  next => simp at h

theorem mask_sound {u : Row} {ts : List Row} (hx : u.x < u.y) (hz : u.z < 64)
    (h : (mask ts).testBit (index u) = true) : ∃ t ∈ ts, u=t ∨ u=t.rev := by
  induction ts with
  | nil => simp [mask] at h
  | cons t ts ih =>
    rw [mask,Nat.testBit_or,Nat.testBit_or,Bool.or_eq_true,Bool.or_eq_true] at h
    rcases h with (h|h)|h
    · exact ⟨t,List.mem_cons_self,Or.inl (bit_sound _ _ hx hz h)⟩
    · exact ⟨t,List.mem_cons_self,Or.inr (bit_sound _ _ hx hz h)⟩
    · obtain ⟨s,hs,hh⟩ := ih h
      exact ⟨s,List.mem_cons_of_mem _ hs,hh⟩

def bannedCorner (t : Row) :=
  !(strongerRules.four t.x t.y t.z) && !(strongerRules.four t.rev.x t.rev.y t.rev.z)

variable {n : ℕ} {a q : ℤ} {v : ℕ → ℕ} {ts : List Row} {H : ℕ}

theorem checkedCorners (h : ts.all bannedCorner = true) : Checked n H ts := by
  intro t ht n q a v _ _ r _ i j k l hij hjk hkl hl
  have hu := List.all_eq_true.mp h _ ht
  have hc := r.corner_test (by have := r.step; omega) hij hjk hkl hl
  change strongerRules.four (row v i j k l).x (row v i j k l).y (row v i j k l).z = true at hc
  constructor <;> intro he <;> rw [he] at hc <;> simp [bannedCorner,hc] at hu

theorem checkedAppend {us : List Row} (h : Checked n H ts) (h' : Checked n H us) :
    Checked n H (ts ++ us) := by
  intro t ht
  exact (List.mem_append.mp ht).elim (h t) (h' t)

def stop (bits x y z : ℕ) := ((bits >>> offset (y-x) (z-x)) % (2^64)) <<< x

theorem stop_ok (h : Checked n (pos n) ts) (hp : pos n < 64)
    (r : Rival n q a v) (hc : Capped n q a v)
    {i j k l : ℕ} (hij : i < j) (hjk : j < k) (hkl : k < l) (hl : l ≤ n) :
    (stop (mask ts) (v i) (v j) (v k)).testBit (v l) = false := by
  apply Bool.eq_false_iff.mpr
  intro heq
  rw [stop,Nat.testBit_shiftLeft,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,
    Bool.and_eq_true,Bool.and_eq_true] at heq
  obtain ⟨_,hz,hh⟩ := heq
  have h₀ := r.rise i j hij (by omega)
  have h₁ := r.rise j k hjk (by omega)
  have h₂ := r.rise k l hkl hl
  have h₃ := (r.le hl le_rfl).trans r.short
  obtain ⟨t,ht,he⟩ := mask_sound (u:=row v i j k l)
    (by simp only [row]; omega) (by simp only [row]; omega) hh
  have hu := h t ht le_rfl r.short r hc hij hjk hkl hl
  exact he.elim hu.1 hu.2

end Extension
end Rudin.Elliptic.Row
