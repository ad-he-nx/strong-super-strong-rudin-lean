/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.LocalMean

@[expose] public section


/-! For every pairing two of the sixteen signed configurations put
exactly one pair in each residue group. -/
namespace Rudin.Distances.Local
open Finset
noncomputable section

def paint (t : Fin 3) (a : Bool) : Choice :=
  (![![a,!a,a,!a], ![a,a,!a,!a], ![a,!a,!a,a]] : Fin 3 → Choice) t

theorem toggle_cancel (c e : Choice) : toggle c (toggle c e) = e := by
  funext j
  simp [toggle]

theorem paint_ne (t : Fin 3) (c : Choice) :
    toggle c (paint t false) ≠ toggle c (paint t true) := by
  intro he
  have hh := congrArg (toggle c) he
  rw [toggle_cancel,toggle_cancel] at hh
  have ht := congrFun hh 0
  fin_cases t <;> simp [paint] at ht

theorem favorable (x : ℝ) (b : Fin 4 → ℝ) (f : Edges) (hf : ∀ j k, j < k → 0 ≤ f j k)
    (r : Edges) (t : Fin 3) (a : Bool)
    (he : ∀ j k, j < k → r j k = model x b f (paint t a) j k) :
    2*x-four b ≤ normalized r t := by
  have h₀₁ := he 0 1 (by decide)
  have h₀₂ := he 0 2 (by decide)
  have h₀₃ := he 0 3 (by decide)
  have h₁₂ := he 1 2 (by decide)
  have h₁₃ := he 1 3 (by decide)
  have h₂₃ := he 2 3 (by decide)
  have hd : paired r 0 = r 0 2 + r 1 3 := rfl
  have hd' : paired r 1 = r 0 1 + r 2 3 := rfl
  have hc := (low_le r 0).trans_eq hd
  have hc' := (low_le r 1).trans_eq hd'
  have hn : ∀ j k : Fin 4, j < k → 0 ≤ f j k := hf
  unfold normalized four
  fin_cases t <;> cases a <;>
    simp [paired,model,paint] at h₀₁ h₀₂ h₀₃ h₁₂ h₁₃ h₂₃ ⊢ <;>
    linarith only [h₀₁,h₀₂,h₀₃,h₁₂,h₁₃,h₂₃,hc,hc',hn 0 1 (by decide),hn 0 2 (by decide),
      hn 0 3 (by decide),hn 1 2 (by decide),hn 1 3 (by decide),hn 2 3 (by decide)]

theorem mean_two {g : Choice → ℝ} {a b : Choice} {r : ℝ} (hg : ∀ e, 0 ≤ g e)
    (hne : a ≠ b) (ha : r ≤ g a) (hb : r ≤ g b) : r/8 ≤ mean g := by
  have hh : ∑ e ∈ ({a,b}:Finset Choice), g e ≤ ∑ e, g e :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun e _ _ => hg e)
  rw [sum_pair hne] at hh
  unfold mean
  linarith

namespace Place
variable {s : Shape} {q A p : ℕ} {i : Fin 3} (v : Place s i q A p)

theorem mean_lower (hp : 5 ≤ p) (t : Fin 3) :
    center s i q A p/4 - ord p (s.U i)/4 ≤ mean (fun e => normalized (v.edge e) t) := by
  by_cases hu : ∀ j, arm s i p j < center s i q A p
  · obtain ⟨c,hc⟩ := v.units hp hu
    have hh (a : Bool) : 2*center s i q A p-ord p (s.U i) ≤
        normalized (v.edge (toggle c (paint t a))) t := by
      rw [←arms]
      apply favorable _ _ (gap s i p) (fun _ _ _ => ord_nonneg _ _) _ _ a
      intro j k hj
      rw [hc _ j k hj,toggle_cancel]
    have hx := mean_two (g:=fun e => normalized (v.edge e) t)
      (fun e => normalized_nonneg _ _) (paint_ne t c) (hh false) (hh true)
    linarith only [hx,ord_nonneg p (s.U i)]
  · push Not at hu
    obtain ⟨j,hj⟩ := hu
    have hh : (0:ℝ) ≤ mean (fun e => normalized (v.edge e) t) := by
      rw [←mean_const 0]
      exact mean_mono fun _ => normalized_nonneg _ _
    linarith only [hh,hj.trans (arm_le s i p j)]

theorem mass_lower (hp : 5 ≤ p) :
    center s i q A p/4 - ord p (s.U i)/4 ≤ v.mass := by
  unfold mass avg
  linarith only [v.mean_lower hp 0,v.mean_lower hp 1,v.mean_lower hp 2]

end Place
end
end Rudin.Distances.Local
