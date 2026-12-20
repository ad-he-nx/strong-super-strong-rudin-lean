/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.ResidueSigns
public import Rudin.Mass

@[expose] public section


/-! Derive all local order rules from an arbitrary normalized order
on a field containing the slopes. -/
namespace Rudin.Distances.Local.Fiber
noncomputable section
variable {F : Type*} [Field F] [CharZero F] {s : Shape} {q A p : ℕ} {i : Fin 3}
    (v : Fiber s i q A p F) {j k : Fin 4}

theorem units (hp : 5 ≤ p) (h : ∀ j, arm s i p j < center s i q A p) :
    ∃ c : Choice, ∀ e j k, j < k →
      v.edge e j k = model (center s i q A p) (arm s i p) (gap s i p) (toggle c e) j k := by
  obtain ⟨c,hc⟩ := v.signs h
  refine ⟨c,?_⟩
  intro e j k hjk
  obtain ⟨hd,hs⟩ := v.par_ne e hjk
  have hh := v.signed_groups hc e j k
  have hm := v.two_min hp (v.root_ne e j) (v.root_ne e k) hd hs
  rw [v.unit e (h j),v.unit e (h k),min_self] at hm
  rw [model,edge]
  split
  next he =>
    rw [ite_eq_left he] at hh
    have hu := hh.resolve_left hd
    have hz : v.val (v.root e j+v.root e k) = 0 := by
      rcases min_choice (v.val (v.root e j-v.root e k)) (v.val (v.root e j+v.root e k))
        with hl|hl <;> linarith
    linarith only [v.diff_order e hjk,hz]
  next he =>
    rw [ite_eq_right he] at hh
    have hu := hh.resolve_left (by intro h'; apply hs; rw [h',neg_add_cancel])
    rw [sub_neg_eq_add] at hu
    rcases min_choice (v.val (v.root e j-v.root e k)) (v.val (v.root e j+v.root e k))
      with hl|hl <;> linarith

def place : Place s i q A p where
  edge := v.edge
  pos := fun e _ _ hj => v.pos e hj
  flip_eq := fun e _ _ hj => v.flip_eq e hj
  units := v.units
  integral := fun hp hx hu e _ _ hj => v.integral hp hx hu e hj

theorem upper : v.place.mass ≤ center s i q A p + ord p (s.V i)/6 := v.place.mass_upper

theorem lower (hp : 5 ≤ p) : center s i q A p/4 - ord p (s.U i)/4 ≤ v.place.mass :=
  v.place.mass_lower hp

theorem common_shift (e : Choice) (t : Fin 3) :
    paired (v.edge e) t =
    paired (fun j k => v.val (v.root e j-v.root e k)) t + ord p (s.U i)/2 := by
  rw [←arms,four]
  fin_cases t <;> simp [paired,edge] <;> ring

def raw (e : Choice) : Edges := fun j k => v.val (v.root e j-v.root e k)

theorem cancellation (e : Choice) (t : Fin 3) :
    normalized (v.edge e) t = normalized (v.raw e) t := by
  unfold normalized low raw
  simp only [v.common_shift,min_add_add_right]
  ring

theorem mass_eq : v.place.mass = avg (fun e => normalized (v.raw e)) := by
  unfold Place.mass
  congr 1
  funext e t
  exact v.cancellation e t

end
end Rudin.Distances.Local.Fiber
