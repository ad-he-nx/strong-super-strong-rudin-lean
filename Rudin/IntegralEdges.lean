/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Edges

@[expose] public section


/-! If the central root is a unit and at most one incident distance
has positive order, the scaled difference is a unit or has order at
least one. There is no half-order exception. -/
namespace Rudin.Distances.Local.Fiber
noncomputable section
variable {F : Type*} [Field F] [CharZero F] {s : Shape} {q A p : ℕ} {i : Fin 3}
    (v : Fiber s i q A p F) {j k : Fin 4}

theorem gap_identity (hj : j < k) :
    v.val ((s.delta i k:F) - s.delta i j) = gap s i p j k := by
  have he : (s.delta i k:F) - s.delta i j = s.separation i j k := by
    unfold Shape.delta Shape.separation
    rw [Nat.cast_sub (s.ordered i hj).le]
    push_cast
    ring
  rw [he,v.nat _ (Arch.sep_pos s i hj)]
  rfl

include v in
theorem arms_zero (hj : j < k) (hu : ord p (s.U i) ≤ 1) (hg : 0 < gap s i p j k) :
    arm s i p j = 0 ∧ arm s i p k = 0 := by
  have hn := (arm_pair hj).trans hu
  have h₀ : (s.delta i k:F) ≠ s.delta i j := by
    intro he
    have hh : s.delta i k = s.delta i j := by exact_mod_cast he
    unfold Shape.delta at hh
    have := s.ordered i hj
    omega
  have ha : arm s i p j = 0 ∨ 1 ≤ arm s i p j := ord_gap _ _
  have hb : arm s i p k = 0 ∨ 1 ≤ arm s i p k := ord_gap _ _
  rcases ha with ha|ha <;> rcases hb with hb|hb
  · exact ⟨ha,hb⟩
  · have hh := v.strict_sub' (delta_cast s i k) (delta_cast s i j) h₀
      (by rw [v.delta_order,v.delta_order]; linarith)
    rw [v.gap_identity hj,v.delta_order] at hh
    linarith
  · have hh := v.strict_sub (delta_cast s i k) (delta_cast s i j) h₀
      (by rw [v.delta_order,v.delta_order]; linarith)
    rw [v.gap_identity hj,v.delta_order] at hh
    linarith
  · linarith

theorem root_gap (e : Choice) (hj : arm s i p j = 0) :
    v.val (v.root e j) = 0 ∨ 1 ≤ v.val (v.root e j) := by
  have hh := v.root_order e j
  rcases ord_square p (v.sample_pos j) (s.all_hits i v.valid j) with hh'|hh'
  · left; linarith
  · right; linarith

theorem integral (hp : 5 ≤ p) (hx : center s i q A p = 0) (hu : ord p (s.U i) ≤ 1)
    (e : Choice) (hj : j < k) : v.edge e j k = 0 ∨ 1 ≤ v.edge e j k := by
  have he := v.flip_eq e hj
  rw [hx,zero_add] at he
  have hg : gap s i p j k = 0 ∨ 1 ≤ gap s i p j k := ord_gap _ _
  rcases hg with hg|hg
  · left; linarith only [v.pos e hj,v.pos (flip j e) hj,he,hg]
  obtain ⟨h₁,h₂⟩ := v.arms_zero hj hu (by linarith)
  have hh := v.edge_min hp e hj
  rw [h₁,h₂,add_zero,zero_div,add_zero] at hh
  have h₃ : min (v.val (v.root e j)) (v.val (v.root e k)) = 0 ∨
      1 ≤ min (v.val (v.root e j)) (v.val (v.root e k)) := by
    rcases le_total (v.val (v.root e j)) (v.val (v.root e k)) with hl|hl
    · rw [min_eq_left hl]; exact v.root_gap e h₁
    · rw [min_eq_right hl]; exact v.root_gap e h₂
  rw [←hh] at h₃
  rcases h₃ with h₃|h₃
  · rcases min_choice (v.edge e j k) (v.edge (flip j e) j k) with hh'|hh'
    · left; linarith
    · right; linarith
  · exact Or.inr (h₃.trans (min_le_left _ _))

end
end Rudin.Distances.Local.Fiber
