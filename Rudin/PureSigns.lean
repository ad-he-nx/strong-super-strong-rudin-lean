/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.ExtraOrder

@[expose] public section


namespace Rudin.Distances.Local
noncomputable section

def pureEdge (x : ℝ) (c : Choice) : Edges := fun j k => if c j = c k then x else 0

theorem pure_separated (x : ℝ) (c : Choice) (hx : x = 0 ∨ 2 ≤ x) : Separated (pureEdge x c) := by
  rcases hx with hx|hx
  · left; simp [paired,pureEdge,hx]
  have h₀ (b : Edges) (h : paired b 0 = paired b 1 ∧ paired b 0 = paired b 2 ∨
      paired b 0 + 4 ≤ paired b 1 ∨ paired b 0 + 4 ≤ paired b 2 ∨
      paired b 1 + 4 ≤ paired b 0) : Separated b := by
    rcases h with he|he|he|he
    · exact Or.inl he
    · exact Or.inr ⟨0,1,he⟩
    · exact Or.inr ⟨0,2,he⟩
    · exact Or.inr ⟨1,0,he⟩
  apply h₀
  cases h₁ : c 0 <;> cases h₂ : c 1 <;> cases h₃ : c 2 <;> cases h₄ : c 3 <;>
    simp [paired,pureEdge,h₁,h₂,h₃,h₄] <;> grind

theorem pure_mean (x : ℝ) (c : Choice) {j k : Fin 4} (hj : j < k) :
    mean (fun e => pureEdge x (toggle c e) j k) = x/2 := by
  apply mean_half (j:=j)
  intro e
  have he : toggle c (flip j e) j = !(toggle c e j) := by
    cases h₁ : c j <;> cases h₂ : e j <;> simp [toggle,flip,h₁,h₂]
  have hk : toggle c (flip j e) k = toggle c e k := by simp [toggle,flip,hj.ne']
  simp only [pureEdge,he,hk]
  cases toggle c e j <;> cases toggle c e k <;> simp

theorem pure_total (x : ℝ) (c : Choice) :
    mean (fun e => six (pureEdge x (toggle c e))) = 3*x := by
  simp only [six,mean_add]
  rw [pure_mean x c (by decide : (0:Fin 4) < 1),pure_mean x c (by decide : (0:Fin 4) < 2),
    pure_mean x c (by decide : (0:Fin 4) < 3),pure_mean x c (by decide : (1:Fin 4) < 2),
    pure_mean x c (by decide : (1:Fin 4) < 3),pure_mean x c (by decide : (2:Fin 4) < 3)]
  ring

namespace Fiber
variable {F : Type*} [Field F] [CharZero F] {s : Shape} {q A p : ℕ} {i : Fin 3}
    (v : Fiber s i q A p F)

theorem compare (hp : 5 ≤ p) (hu : ord p (s.U i) ≤ 1) :
    ∃ c : Choice, ∀ e, Extra (v.edge e) (pureEdge (center s i q A p) (toggle c e)) := by
  rcases center_gap s i p v.valid with hx|hx
  · refine ⟨fun _ => false,?_⟩
    intro e j k hj
    simpa [pureEdge,hx] using (show Step (v.edge e j k) from v.integral hp hx hu e hj)
  have he := v.no_single (by linarith) hu
  have hb (j : Fin 4) : arm s i p j = 0 := le_antisymm ((arm_le s i p j).trans_eq he)
    (ord_nonneg _ _)
  obtain ⟨c,hc⟩ := v.units hp (fun j => by rw [hb]; linarith)
  refine ⟨c,?_⟩
  intro e j k hj
  rw [hc _ _ _ hj,model,pureEdge,hb,hb]
  split
  · simpa using (show Step (gap s i p j k) from ord_gap _ _)
  · simp [Step]

theorem count_extra (hp : 5 ≤ p) (hu : ord p (s.U i) ≤ 1) :
    ∃ b : Choice → ℝ, mean b = ord p (s.V i)/2 ∧ ∀ e, 0 ≤ b e ∧
      (0 < spread (v.edge e) → spread (v.edge e) < 4 →
        1 ≤ b e ∧ (spread (v.edge e) < 1 → 2 ≤ b e)) := by
  obtain ⟨c,hc⟩ := v.compare hp hu
  refine ⟨fun e => six (v.edge e) - six (pureEdge (center s i q A p) (toggle c e)),?_,?_⟩
  · have hh : mean (fun e => six (v.edge e)) = 3*center s i q A p + ord p (s.V i)/2 :=
      v.place.total
    rw [mean_sub,hh,pure_total]
    ring
  · intro e
    exact ⟨(hc e).nn,(hc e).count (pure_separated _ _ (center_gap s i p v.valid))⟩

end Fiber
end
end Rudin.Distances.Local
