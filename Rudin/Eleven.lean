/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.CornerRules
public import Rudin.Small

@[expose] public section


/-! The maximum through eleven, including arbitrary integer starts.
All shape lists are recomputed by kernel reduction. -/
namespace Rudin
open RudinABC

def fiveList : List (List ℕ) := [
  [1,2,4],
  [1,2,5],
  [2,3,4],
  [2,5,6],
  [3,4,5],
  [3,5,6]]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem five_table :
    ∀ a : Fin 8, 0 < a.val →
    ∀ b : Fin 8, a.val < b.val →
    ∀ c : Fin 8, b.val < c.val →
    strongerRules.four a.val b.val c.val = true →
    ∀ d : Fin 8, c.val < d.val →
    strongerRules.four a.val b.val d.val = true →
    strongerRules.four a.val c.val d.val = true →
    strongerRules.four b.val c.val d.val = true →
    strongerRules.four (b.val-a.val) (c.val-a.val) (d.val-a.val) = true →
      d.val = 7 ∧ [a.val,b.val,c.val] ∈ fiveList := by
  decide +kernel

theorem Chain.five_candidates {q a : ℤ} {v : ℕ → ℕ} (h : Chain 4 q a v)
    (hq : 0 < q) (hl : v 4 ≤ 7) :
    v 4 = 7 ∧ [v 1,v 2,v 3] ∈ fiveList := by
  have h0 := h.rise 0 1 (by decide) (by decide)
  have h1 := h.rise 1 2 (by decide) (by decide)
  have h2 := h.rise 2 3 (by decide) (by decide)
  have h3 := h.rise 3 4 (by decide) (by decide)
  have ho := h.start
  have tst := @Chain.corner_test 4 a q v h hq
  have z (i j k : ℕ) (hi : 0 < i) (hj : i < j) (hk : j < k) (hm : k ≤ 4) :
      strongerRules.four (v i) (v j) (v k) = true := by
    simpa only [ho,Nat.sub_zero] using tst hi hj hk hm
  exact five_table
    ⟨v 1,by omega⟩ (by change 0 < v 1; omega)
    ⟨v 2,by omega⟩ h1
    ⟨v 3,by omega⟩ h2
    (z 1 2 3 (by decide) (by decide) (by decide) (by decide))
    ⟨v 4,by omega⟩ h3
    (z 1 2 4 (by decide) (by decide) (by decide) (by decide))
    (z 1 3 4 (by decide) (by decide) (by decide) (by decide))
    (z 2 3 4 (by decide) (by decide) (by decide) (by decide))
    (tst (by decide : 1 < 2) (by decide : 2 < 3) (by decide : 3 < 4) (by decide))

def sixList : List (List ℕ) := [
  [1,2,4,7],
  [1,2,5,9],
  [1,2,6,9],
  [1,3,5,10],
  [1,3,6,10],
  [1,3,7,8],
  [1,4,7,9],
  [1,5,8,10],
  [1,6,8,10],
  [2,3,4,7],
  [2,3,4,8],
  [2,4,7,8],
  [2,4,7,10],
  [2,5,6,7],
  [2,5,6,9],
  [2,5,9,10],
  [2,6,9,10],
  [3,4,5,7],
  [3,4,7,9],
  [3,4,8,10],
  [3,5,6,7],
  [3,7,8,9],
  [4,5,6,8],
  [4,5,6,9],
  [4,6,7,8],
  [4,7,8,9],
  [4,7,9,10]]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
set_option synthInstance.maxSize 1024 in
private theorem six_table :
    ∀ a : Fin 12, 0 < a.val →
    ∀ b : Fin 12, a.val < b.val →
    ∀ c : Fin 12, b.val < c.val →
    strongerRules.four a.val b.val c.val = true →
    ∀ d : Fin 12, c.val < d.val →
    strongerRules.four a.val b.val d.val = true →
    strongerRules.four a.val c.val d.val = true →
    strongerRules.four b.val c.val d.val = true →
    strongerRules.four (b.val-a.val) (c.val-a.val) (d.val-a.val) = true →
    ∀ e : Fin 12, d.val < e.val →
    strongerRules.four a.val b.val e.val = true →
    strongerRules.four a.val c.val e.val = true →
    strongerRules.four a.val d.val e.val = true →
    strongerRules.four b.val c.val e.val = true →
    strongerRules.four b.val d.val e.val = true →
    strongerRules.four c.val d.val e.val = true →
    strongerRules.four (b.val-a.val) (c.val-a.val) (e.val-a.val) = true →
    strongerRules.four (b.val-a.val) (d.val-a.val) (e.val-a.val) = true →
    strongerRules.four (c.val-a.val) (d.val-a.val) (e.val-a.val) = true →
    strongerRules.four (c.val-b.val) (d.val-b.val) (e.val-b.val) = true →
      e.val = 11 ∧ [a.val,b.val,c.val,d.val] ∈ sixList := by
  decide +kernel

theorem Chain.six_candidates {q a : ℤ} {v : ℕ → ℕ} (h : Chain 5 q a v)
    (hq : 0 < q) (hl : v 5 ≤ 11) :
    v 5 = 11 ∧ [v 1,v 2,v 3,v 4] ∈ sixList := by
  have h0 := h.rise 0 1 (by decide) (by decide)
  have h1 := h.rise 1 2 (by decide) (by decide)
  have h2 := h.rise 2 3 (by decide) (by decide)
  have h3 := h.rise 3 4 (by decide) (by decide)
  have h4 := h.rise 4 5 (by decide) (by decide)
  have ho := h.start
  have tst := @Chain.corner_test 5 a q v h hq
  have z (i j k : ℕ) (hi : 0 < i) (hj : i < j) (hk : j < k) (hm : k ≤ 5) :
      strongerRules.four (v i) (v j) (v k) = true := by
    simpa only [ho,Nat.sub_zero] using tst hi hj hk hm
  exact six_table
    ⟨v 1,by omega⟩ (by change 0 < v 1; omega)
    ⟨v 2,by omega⟩ h1
    ⟨v 3,by omega⟩ h2
    (z 1 2 3 (by decide) (by decide) (by decide) (by decide))
    ⟨v 4,by omega⟩ h3
    (z 1 2 4 (by decide) (by decide) (by decide) (by decide))
    (z 1 3 4 (by decide) (by decide) (by decide) (by decide))
    (z 2 3 4 (by decide) (by decide) (by decide) (by decide))
    (tst (by decide : 1 < 2) (by decide : 2 < 3) (by decide : 3 < 4) (by decide))
    ⟨v 5,by omega⟩ h4
    (z 1 2 5 (by decide) (by decide) (by decide) (by decide))
    (z 1 3 5 (by decide) (by decide) (by decide) (by decide))
    (z 1 4 5 (by decide) (by decide) (by decide) (by decide))
    (z 2 3 5 (by decide) (by decide) (by decide) (by decide))
    (z 2 4 5 (by decide) (by decide) (by decide) (by decide))
    (z 3 4 5 (by decide) (by decide) (by decide) (by decide))
    (tst (by decide : 1 < 2) (by decide : 2 < 3) (by decide : 3 < 5) (by decide))
    (tst (by decide : 1 < 2) (by decide : 2 < 4) (by decide : 4 < 5) (by decide))
    (tst (by decide : 1 < 3) (by decide : 3 < 4) (by decide : 4 < 5) (by decide))
    (tst (by decide : 2 < 3) (by decide : 3 < 4) (by decide : 4 < 5) (by decide))

theorem through_eleven (N : ℕ) (hl : 6 ≤ N) (hu : N ≤ 11) :
    Qmax N = QZ N 24 1 := by
  by_cases hn : N ≤ 8
  · exact early_maximum N hl hn
  obtain ⟨q,a,hq,he⟩ := attained N
  apply le_antisymm _ (le_Qmax N 1 (by decide : (0:ℤ) < 24))
  rw [← he]
  by_contra! hc
  have h₅ : 4 < QZ N 24 1 := (more_iff _ _).mpr (by rw [show pos 4 = 7 by decide]; omega)
  obtain ⟨s,v,hv,h⟩ := extract (by omega : 5 < QZ N q a)
  have := (h.six_candidates hq (by omega)).1
  omega

end Rudin
