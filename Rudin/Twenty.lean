/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.StepRange
public import Rudin.Step9240
public import Rudin.Step10920
public import Rudin.Step14280
public import Rudin.Step15015
public import Rudin.Step15960
public import Rudin.Step17160
public import Rudin.Step18480
public import Rudin.Step19320
public import Rudin.Step19635

@[expose] public section


namespace Rudin
open RudinABC Stencil

theorem certified_steps : AllCandidates := by
  intro q hq
  simp only [family,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨_,step9240⟩
  · exact ⟨_,step10920⟩
  · exact ⟨_,step14280⟩
  · exact ⟨_,step15015⟩
  · exact ⟨_,step15960⟩
  · exact ⟨_,step17160⟩
  · exact ⟨_,step18480⟩
  · exact ⟨_,step19320⟩
  · exact ⟨_,step19635⟩

theorem Rival.over_twenty {n : ℕ} {a q : ℤ} {v : ℕ → ℕ} (r : Rival n q a v) :
    20000 < q.natAbs := r.large_step certified_steps

variable {N : ℕ} {q a : ℤ}

theorem through_20000 (hN : 6 ≤ N) (hq : 0 < q) (hl : q ≤ 20000) :
    QZ N q a ≤ QZ N 24 1 :=
  sizes_bound certified_steps hN hq hl

theorem through_20000_jump (hN : 8 ≤ N) (hj : Jump N) (hq : 0 < q) (hl : q ≤ 20000) :
    QZ N q a = QZ N 24 1 ↔ ∃ b : ℕ, 0 < b ∧ q = 24 * (b:ℤ)^2 ∧ a = (b:ℤ)^2 :=
  sizes_jump certified_steps hN hj hq hl

theorem through_20000_super (hN : 8 ≤ N) (hj : Jump N) (hq : 0 < q) (hl : q ≤ 20000)
    (hs : Squarefree (Int.gcd a q)) :
    QZ N q a = QZ N 24 1 ↔ q = 24 ∧ a = 1 :=
  (through_20000_jump hN hj hq hl).trans (unscale hs)

end Rudin
