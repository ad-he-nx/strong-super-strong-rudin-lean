/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Fiber

@[expose] public section


namespace Rudin.Distances.Local
noncomputable section

theorem ord_square (p : ℕ) {n : ℕ} (hn : 0 < n) (h : IsSquare n) :
    ord p n = 0 ∨ 2 ≤ ord p n := by
  obtain ⟨x,hx⟩ := h
  have hx' : 0 < x := by by_contra! hle; simp [hx,show x = 0 by omega] at hn
  rw [hx,ord_mul p hx' hx']
  rcases ord_gap p x with hh|hh
  · left; linarith
  · right; linarith

theorem arm_pair {s : Shape} {p : ℕ} {i : Fin 3} {j k : Fin 4} (hj : j < k) :
    arm s i p j + arm s i p k ≤ ord p (s.U i) := by
  have hp (t : Fin 4) : 0 ≤ arm s i p t := ord_nonneg _ _
  rw [←arms,four]
  fin_cases j <;> fin_cases k <;> first | exact absurd hj (by decide) |
    (simp only [Fin.reduceFinMk]; linarith [hp 0,hp 1,hp 2,hp 3])

namespace Fiber
variable {F : Type*} [Field F] [CharZero F] {s : Shape} {q A p : ℕ} {i : Fin 3}
    (v : Fiber s i q A p F) {j k : Fin 4}

def edge (e : Choice) (j k : Fin 4) :=
  v.val (v.root e j - v.root e k) + (arm s i p j+arm s i p k)/2

theorem pos (e : Choice) (hj : j < k) : 0 ≤ v.edge e j k := by
  have hh := v.sub (v.root_ne e j) (v.root_ne e k) (v.par_ne e hj).1
  have hx := v.root_order e j
  have hy := v.root_order e k
  have hv (l : Fin 4) : 0 ≤ arm s i p l := ord_nonneg _ _
  unfold edge
  rcases le_total (v.val (v.root e j)) (v.val (v.root e k)) with he|he
  · rw [min_eq_left he] at hh
    linarith only [hh,hx,hv k,ord_nonneg p (s.sample i q A j)]
  · rw [min_eq_right he] at hh
    linarith only [hh,hy,hv j,ord_nonneg p (s.sample i q A k)]

theorem plus_edge (e : Choice) (hj : j < k) :
    v.edge (flip j e) j k =
    v.val (v.root e j + v.root e k) + (arm s i p j + arm s i p k)/2 := by
  have he : v.root (flip j e) j = -v.root e j := by cases h : e j <;> simp [root,flip,h]
  have hk : v.root (flip j e) k = v.root e k := by simp [root,flip,hj.ne']
  rw [edge,he,hk,neg_sub_left,v.neg,add_comm (v.root e k)]

theorem flip_eq (e : Choice) (hj : j < k) :
    v.edge e j k + v.edge (flip j e) j k = center s i q A p + gap s i p j k := by
  rw [v.plus_edge e hj,edge]
  linarith only [v.diff_order e hj]

theorem edge_min (hp : 5 ≤ p) (e : Choice) (hj : j < k) :
    min (v.edge e j k) (v.edge (flip j e) j k) =
    min (v.val (v.root e j)) (v.val (v.root e k)) + (arm s i p j+arm s i p k)/2 := by
  rw [v.plus_edge e hj,edge,min_add_add_right,
    v.two_min hp (v.root_ne e j) (v.root_ne e k) (v.par_ne e hj).1 (v.par_ne e hj).2]

theorem q_unit (hx : 0 < center s i q A p) : v.val (q:F) = 0 :=
  v.unit_step (s.val_cop v.valid.primitive i) v.valid.step (s.val_pos q v.valid.positive i) hx

theorem unit (e : Choice) (hj : arm s i p j < center s i q A p) :
    v.val (v.root e j) = 0 := by
  have hh := v.centered_order e j
  have hu := v.q_unit (lt_of_le_of_lt (ord_nonneg _ _) hj)
  have he : (v.root e j)^2 ≠ (q:F) := by
    intro he'
    have h₀ := v.center_eq e j
    rw [he',sub_self,zero_mul] at h₀
    exact (by exact_mod_cast (s.val_pos q v.valid.positive i).ne' : (s.value q A i:F) ≠ 0) h₀.symm
  have h₁ := pow_ne_zero 2 (v.root_ne e j)
  have h₂ : (q:F) ≠ 0 := by exact_mod_cast v.valid.step.ne'
  rcases lt_trichotomy (v.val ((v.root e j)^2)) (v.val (q:F)) with hl|hl|hl
  · linarith only [hu,hh,hj,hl,v.strict_sub h₁ h₂ he hl]
  · linarith only [hu,hl,v.sq_val (v.root_ne e j)]
  · linarith only [hu,hh,hj,v.strict_sub' h₁ h₂ he hl]

include v in
theorem no_single (hx : 0 < center s i q A p) (hb : ord p (s.U i) ≤ 1) :
    ord p (s.U i) = 0 := by
  have hx' := (center_gap s i p v.valid).resolve_left hx.ne'
  have ha (j : Fin 4) : arm s i p j = 0 := by
    have hu := (arm_le s i p j).trans hb
    let e : Choice := fun _ => false
    have hr := v.root_order e j
    rw [v.unit e (by linarith only [hu,hx'] : arm s i p j < center s i q A p)] at hr
    rcases ord_square p (v.sample_pos j) (s.all_hits i v.valid j) with hh|hh <;> linarith
  rw [←arms,four,ha,ha,ha,ha]; norm_num

end Fiber
end
end Rudin.Distances.Local
