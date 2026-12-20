/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Quartets

@[expose] public section


/-! Exact strong bounds at the first three lengths and a finite list
of positions for a putative failure of uniqueness at eight. -/
namespace Rudin
open RudinABC

def middles : List ℕ := [124,125,136,145,146,234,235,236,245,256,345,356]

set_option maxHeartbeats 800000 in
private theorem five_patterns : ∀ a b c d : Fin 8, 0 < a.val → a.val < b.val →
    b.val < c.val → c.val < d.val →
    rectangles.four a.val b.val c.val = true →
    rectangles.four a.val b.val d.val = true →
    rectangles.four a.val c.val d.val = true →
    rectangles.four b.val c.val d.val = true →
    rectangles.four (b.val-a.val) (c.val-a.val) (d.val-a.val) = true →
      d.val = 7 ∧ 100*a.val+10*b.val+c.val ∈ middles := by
  decide +kernel

theorem Chain.five_shapes {q a : ℤ} {v : ℕ → ℕ} (h : Chain 4 q a v)
    (hq : 0 < q) (hl : v 4 ≤ 7) :
    v 4 = 7 ∧ 100*v 1+10*v 2+v 3 ∈ middles := by
  have ha := h.rise 0 1 (by decide) (by decide)
  have hb := h.rise 1 2 (by decide) (by decide)
  have hc := h.rise 2 3 (by decide) (by decide)
  have hd := h.rise 3 4 (by decide) (by decide)
  have tst := @Chain.test 4 a q v h hq
  have z (i j k : ℕ) (hi : 0 < i) (hj : i < j) (hk : j < k) (hm : k ≤ 4) :
      rectangles.four (v i) (v j) (v k) = true := by
    simpa only [h.start,Nat.sub_zero] using tst hi hj hk hm
  exact five_patterns ⟨v 1,by omega⟩ ⟨v 2,by omega⟩ ⟨v 3,by omega⟩ ⟨v 4,by omega⟩
    (by change 0 < v 1; omega) hb hc hd
    (z 1 2 3 (by decide) (by decide) (by decide) (by decide))
    (z 1 2 4 (by decide) (by decide) (by decide) (by decide))
    (z 1 3 4 (by decide) (by decide) (by decide) (by decide))
    (z 2 3 4 (by decide) (by decide) (by decide) (by decide))
    (tst (by decide : 1 < 2) (by decide : 2 < 3) (by decide : 3 < 4) le_rfl)

theorem Chain.five_span {q a : ℤ} {v : ℕ → ℕ} (h : Chain 4 q a v)
    (hq : 0 < q) : 7 ≤ v 4 := by
  by_contra! hlt
  exact hlt.ne (h.five_shapes hq hlt.le).1

theorem early_maximum (N : ℕ) (hl : 6 ≤ N) (hu : N ≤ 8) :
    Qmax N = QZ N 24 1 := by
  obtain ⟨q,a,hq,he⟩ := attained N
  apply le_antisymm _ (le_Qmax N 1 (by decide : (0:ℤ) < 24))
  rw [← he]
  by_contra! hc
  by_cases hn : N ≤ 7
  · have h₄ : 3 < QZ N 24 1 := (more_iff _ _).mpr (by rw [show pos 3 = 5 by decide]; omega)
    obtain ⟨s,v,hv,h⟩ := extract (by omega : 4 < QZ N q a)
    have := h.five_span hq
    omega
  · have h₅ : 4 < QZ N 24 1 := (more_iff _ _).mpr (by rw [show pos 4 = 7 by decide]; omega)
    obtain ⟨s,v,hv,h⟩ := extract (by omega : 5 < QZ N q a)
    have := (h.subchain (by decide : 4 ≤ 5)).five_span hq
    have := h.rise 4 5 (by decide) le_rfl
    omega

end Rudin
