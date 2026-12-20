/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.ShortCap

@[expose] public section


namespace Rudin.Elliptic

namespace Pattern
variable (p : Pattern)

def kills (d j : ℤ) (M : ℕ) :=
  (List.range' 3 ((M-1)/2) 2).all fun k => !(p.fifth d j k)

theorem kills_spec {M k : ℕ} {d j : ℤ} (h : p.kills d j M = true)
    (hk : Odd k) (hk' : k ≠ 1) (hm : k ≤ M) : p.fifth d j k = false := by
  obtain ⟨l,hl⟩ := hk
  have ha := List.all_eq_true.mp h k (List.mem_range'.mpr ⟨l-1,by omega,by omega⟩)
  simpa using ha

theorem reverse_fifth (k : ℕ) (d j : ℤ) :
    p.fifth (-d) (-j) k = p.fifth d j k := by
  unfold fifth ratioPair possibleAt
  dsimp only
  simp only [mul_neg,neg_mul,Int.gcd_neg,←neg_add,neg_neg]

theorem reverse_kills {M : ℕ} {d j : ℤ} (h : p.kills d j M = true) :
    p.kills (-d) (-j) M = true := by
  simpa only [kills,reverse_fifth] using h

/-- Fixed data that apply to every additional offset at this quartet. -/
structure Ready (p : Pattern) (M : ℕ) : Prop where
  group : GroupTests p
  small : p.c ≤ 2048
  odd : p.oddTest = true
  free : p.parentFree = true
  cover : ∃ L, p.z₀.cover ⟨L,M,[],false⟩ = true

def prepared (mods : List ℕ) (j L M : ℕ) :=
  p.groupTest mods j && decide (p.c ≤ 2048) && p.oddTest && p.parentFree &&
    p.z₀.cover ⟨L,M,[],false⟩

theorem prepared_sound {mods : List ℕ} {j L M : ℕ} (h : p.prepared mods j L M = true) :
    p.Ready M := by
  simp only [prepared,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hg,hs⟩,ho⟩,hf⟩,ht⟩ := h
  exact ⟨p.group_sound hg,hs,ho,hf,L,ht⟩

end Pattern
variable {n : ℕ} {a q : ℤ} {v : ℕ → ℕ} {p : Pattern} {i M : ℕ} {d j : ℤ}

theorem Occurs.ban_fifth (o : Occurs n v p i d) (r : Rival n q a v) (hc : Capped n q a v)
    (hr : p.Ready M) (ht : p.kills d j M = true)
    (hf : ∃ l, l ≤ n ∧ (v l:ℤ) = v i + j) : False := by
  obtain ⟨k,hk,hk',he⟩ := o.multiple_P r hr.group hr.small hr.odd hr.free
  obtain ⟨L,hl⟩ := hr.cover
  have hu := o.limited r hc hr.small he hl
  obtain ⟨l,hl',hl''⟩ := hf
  have hp := o.fifth_hit r he hl'
  rw [hl'',add_sub_cancel_left] at hp
  exact Bool.false_ne_true ((p.kills_spec ht hk hk' hu).symm.trans hp)

end Rudin.Elliptic
