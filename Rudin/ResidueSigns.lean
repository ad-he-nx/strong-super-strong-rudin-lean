/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.IntegralEdges

@[expose] public section


/-! Congruence of local units is an equivalence relation. When all
four squared slopes reduce to q, signs can be chosen to put the four
slopes in a single residue class. -/
namespace Rudin.Distances.Local
noncomputable section
variable {F : Type*} [Field F] [CharZero F] {s : Shape} {q A p : ℕ} {i : Fin 3}

namespace Order
variable (v : Order p F) {x y z : F}

def Near (x y : F) := x = y ∨ 0 < v.val (x-y)

theorem symm (h : v.Near x y) : v.Near y x := by
  rcases h with he|hl
  · exact Or.inl he.symm
  · exact Or.inr (by rwa [v.sub_swap])

theorem trans (h₁ : v.Near x y) (h₂ : v.Near y z) : v.Near x z := by
  by_cases hx : x = y
  · rwa [hx]
  by_cases hy : y = z
  · rwa [←hy]
  by_cases he : x = z
  · exact Or.inl he
  have hh := v.add (sub_ne_zero.mpr hx) (sub_ne_zero.mpr hy)
    (by rw [sub_add_sub_cancel]; exact sub_ne_zero.mpr he)
  rw [sub_add_sub_cancel] at hh
  exact Or.inr ((lt_min (h₁.resolve_left hx) (h₂.resolve_left hy)).trans_le hh)

theorem both_neg (h : v.Near x y) : v.Near (-x) (-y) := by
  rcases h with he|hl
  · exact Or.inl (by rw [he])
  · exact Or.inr (by rw [neg_sub_neg,v.sub_swap]; exact hl)

end Order

namespace Fiber
variable (v : Fiber s i q A p F) {j k : Fin 4}

theorem close_squares (e : Choice) (hj : arm s i p j < center s i q A p)
    (hk : arm s i p k < center s i q A p) (hjk : j < k) :
    0 < v.val (v.root e j - v.root e k) + v.val (v.root e j + v.root e k) := by
  obtain ⟨hd,hs⟩ := v.par_ne e hjk
  have he : (v.root e j)^2-(q:F) ≠ (v.root e k)^2-q := by
    intro he'
    apply mul_ne_zero (sub_ne_zero.mpr hd) hs
    linear_combination he'
  have hn (l : Fin 4) : (v.root e l)^2-(q:F) ≠ 0 := left_ne_zero_of_mul
    (by rw [v.center_eq]; exact_mod_cast (s.val_pos q v.valid.positive i).ne' :
      ((v.root e l)^2-(q:F))*(s.delta i l:F) ≠ 0)
  have hh := v.sub (hn j) (hn k) he
  rw [show (v.root e j)^2-(q:F)-((v.root e k)^2-q) =
      (v.root e j-v.root e k)*(v.root e j+v.root e k) by ring,
    v.mul (sub_ne_zero.mpr hd) hs] at hh
  exact (lt_min (by linarith only [v.centered_order e j,hj])
    (by linarith only [v.centered_order e k,hk])).trans_le hh

theorem signs (h : ∀ j, arm s i p j < center s i q A p) :
    ∃ c : Choice, ∀ j k, v.Near (v.root c j) (v.root c k) := by
  have hh (j : Fin 4) : ∃ b : Bool, v.Near (v.z 0) (if b then -v.z j else v.z j) := by
    by_cases hj : j = 0
    · exact ⟨false,Or.inl (by simp [hj])⟩
    have hu := v.close_squares (fun _ => false) (h 0) (h j) (by omega)
    simp [root] at hu
    by_cases ht : 0 < v.val (v.z 0-v.z j)
    · exact ⟨false,Or.inr ht⟩
    · exact ⟨true,Or.inr (by simp; linarith)⟩
  choose c hc using hh
  exact ⟨c,fun j k => v.trans (v.symm (hc j)) (hc k)⟩

theorem sign_change (e c : Choice) (j : Fin 4) :
    v.root e j = if toggle c e j then -v.root c j else v.root c j := by
  cases h₁ : e j <;> cases h₂ : c j <;> simp [root,toggle,h₁,h₂]

theorem signed_groups {c : Choice} (hc : ∀ j k, v.Near (v.root c j) (v.root c k))
    (e : Choice) (j k : Fin 4) : if toggle c e j = toggle c e k then
      v.Near (v.root e j) (v.root e k) else v.Near (v.root e j) (-v.root e k) := by
  rw [v.sign_change e c j,v.sign_change e c k]
  cases h₁ : toggle c e j <;> cases h₂ : toggle c e k <;>
    simp only [Bool.false_eq_true,ite_true,ite_false,neg_neg,Bool.true_eq_false] <;>
    first | exact hc j k | exact v.both_neg (hc j k)

end Fiber
end
end Rudin.Distances.Local
