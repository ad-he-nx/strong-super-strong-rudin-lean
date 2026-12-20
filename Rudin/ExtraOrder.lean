/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Peak

@[expose] public section


/-! A deterministic substitute for the union bound. An exceptional
spread below four costs at least one unit of additional edge order.
A spread strictly between zero and one costs at least two. -/
namespace Rudin.Distances.Local
noncomputable section

def Step (x : ℝ) : Prop := x = 0 ∨ 1 ≤ x
theorem Step.nn {x : ℝ} (h : Step x) : 0 ≤ x := h.elim (fun h => h.ge) (fun h => by linarith)
theorem Step.add {x y : ℝ} (h : Step x) (g : Step y) : Step (x+y) := by
  rcases h with h|h
  · rwa [h,zero_add]
  · exact Or.inr (h.trans (le_add_of_nonneg_right g.nn))

def Separated (b : Edges) : Prop :=
  (paired b 0 = paired b 1 ∧ paired b 0 = paired b 2) ∨ ∃ j k, paired b j + 4 ≤ paired b k

def Extra (r b : Edges) : Prop := ∀ j k, j < k → Step (r j k-b j k)

theorem Extra.pairs {r b : Edges} (h : Extra r b) (t : Fin 3) : Step (paired r t-paired b t) := by
  have hh {j k l m : Fin 4} (hj : j < k) (hl : l < m) :
      Step (r j k+r l m-(b j k+b l m)) := by
    rw [show r j k+r l m-(b j k+b l m) = (r j k-b j k)+(r l m-b l m) by ring]
    exact (h _ _ hj).add (h _ _ hl)
  fin_cases t
  · exact hh (by decide : (0:Fin 4) < 2) (by decide : (1:Fin 4) < 3)
  · exact hh (by decide : (0:Fin 4) < 1) (by decide : (2:Fin 4) < 3)
  · exact hh (by decide : (0:Fin 4) < 3) (by decide : (1:Fin 4) < 2)

theorem all_pairs (r : Edges) : paired r 0 + paired r 1 + paired r 2 = six r := by
  simp [paired,six]
  ring

theorem Extra.le {r b : Edges} (h : Extra r b) (t : Fin 3) :
    paired r t - paired b t ≤ six r - six b := by
  rw [←all_pairs,←all_pairs]
  fin_cases t <;> simp only [Fin.reduceFinMk] <;>
    linarith only [(h.pairs 0).nn,(h.pairs 1).nn,(h.pairs 2).nn]

theorem Extra.nn {r b : Edges} (h : Extra r b) : 0 ≤ six r-six b :=
  (h.pairs 0).nn.trans (h.le 0)

theorem Extra.flat {r b : Edges} (h : Extra r b)
    (hb : paired b 0 = paired b 1 ∧ paired b 0 = paired b 2)
    (hs : 0 < spread r) :
    1 ≤ six r-six b ∧ (spread r < 1 → 2 ≤ six r-six b) := by
  have hex : ∃ t, 1 ≤ paired r t - paired b t := by
    by_contra! hbad
    have hh (t) : paired r t = paired b t :=
      sub_eq_zero.mp ((h.pairs t).resolve_right (hbad t).not_ge)
    simp only [spread,low,high,hh,←hb.1,←hb.2,min_self,max_self,sub_self,lt_self_iff_false] at hs
  obtain ⟨t,ht⟩ := hex
  refine ⟨ht.trans (h.le _),?_⟩
  intro hl
  have he (k : Fin 3) : paired b k = paired b 0 := by
    fin_cases k
    · rfl
    · exact hb.1.symm
    · exact hb.2.symm
  have hh (k : Fin 3) : 1 ≤ paired r k - paired b k := by
    apply (h.pairs k).resolve_left
    intro hz
    unfold spread at hl
    linarith only [ht,hz,he k,he t,hl,low_le r k,le_high r t]
  rw [←all_pairs,←all_pairs]
  linarith only [hh 0,hh 1,hh 2]

theorem Extra.count {r b : Edges} (h : Extra r b) (hb : Separated b)
    (hs : 0 < spread r) (hu : spread r < 4) :
    1 ≤ six r-six b ∧ (spread r < 1 → 2 ≤ six r-six b) := by
  rcases hb with hh|⟨j,k,hk⟩
  · exact h.flat hh hs
  have he : 4 ≤ spread r + (paired r j-paired b j) := by
    unfold spread
    linarith only [hk,low_le r j,le_high r k,(h.pairs k).nn]
  have h₁ := (h.pairs j).resolve_left (by linarith only [he,hu])
  exact ⟨h₁.trans (h.le j),fun hl => by linarith only [hl,he,h.le j]⟩

end
end Rudin.Distances.Local
