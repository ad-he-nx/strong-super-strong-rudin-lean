/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Orders

@[expose] public section


/-! The edge order includes half the orders of its two incident
distances. Thus all three pairings receive exactly the same additive
shift. Subtracting the minimum cancels the shift. -/
namespace Rudin.Distances.Local
noncomputable section

abbrev Edges := Fin 4 → Fin 4 → ℝ

def paired (r : Edges) : Fin 3 → ℝ :=
  ![r 0 2+r 1 3, r 0 1+r 2 3, r 0 3+r 1 2]

def low (r : Edges) := min (paired r 0) (min (paired r 1) (paired r 2))
def high (r : Edges) := max (paired r 0) (max (paired r 1) (paired r 2))
def normalized (r : Edges) (t : Fin 3) := paired r t - low r
def spread (r : Edges) := high r - low r

theorem low_le (r : Edges) (t : Fin 3) : low r ≤ paired r t := by
  fin_cases t
  · exact min_le_left _ _
  · exact (min_le_right _ _).trans (min_le_left _ _)
  · exact (min_le_right _ _).trans (min_le_right _ _)

theorem le_high (r : Edges) (t : Fin 3) : paired r t ≤ high r := by
  fin_cases t
  · exact le_max_left _ _
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)

theorem normalized_nonneg (r : Edges) (t : Fin 3) : 0 ≤ normalized r t :=
  sub_nonneg.mpr (low_le _ _)

def toggle (a b : Choice) : Choice := fun j => xor (a j) (b j)

def model (x : ℝ) (b : Fin 4 → ℝ) (f : Edges) (c : Choice) : Edges := fun j k =>
  if c j = c k then x + f j k - (b j+b k)/2 else (b j+b k)/2

structure Place (s : Shape) (i : Fin 3) (q A p : ℕ) where
  edge : Choice → Edges
  pos : ∀ e j k, j < k → 0 ≤ edge e j k
  flip_eq : ∀ e j k, j < k → edge e j k + edge (flip j e) j k =
    center s i q A p + gap s i p j k
  units : 5 ≤ p → (∀ j, arm s i p j < center s i q A p) → ∃ c : Choice, ∀ e j k, j < k →
    edge e j k = model (center s i q A p) (arm s i p) (gap s i p) (toggle c e) j k
  integral : 5 ≤ p → center s i q A p = 0 → ord p (s.U i) ≤ 1 → ∀ e j k, j < k →
    edge e j k = 0 ∨ 1 ≤ edge e j k

namespace Place
variable {s : Shape} {q A p : ℕ} {i : Fin 3} (v : Place s i q A p)

def mass := avg (fun e => normalized (v.edge e))

theorem low_nonneg (e : Choice) : 0 ≤ low (v.edge e) := by
  have hh {j k : Fin 4} (h : j < k) := v.pos e _ _ h
  simp only [low,le_min_iff,paired,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  exact ⟨add_nonneg (hh (by decide)) (hh (by decide)),
    add_nonneg (hh (by decide)) (hh (by decide)),add_nonneg (hh (by decide)) (hh (by decide))⟩

theorem mass_nonneg : 0 ≤ v.mass := by
  rw [←avg_const 0,mass]
  exact avg_mono (fun _ _ => normalized_nonneg _ _)

theorem edge_mean {j k : Fin 4} (hj : j < k) :
    mean (fun e => v.edge e j k) = (center s i q A p + gap s i p j k)/2 :=
  mean_half (j:=j) fun e => v.flip_eq e j k hj

theorem total : mean (fun e => six (v.edge e)) = 3*center s i q A p + ord p (s.V i)/2 := by
  simp only [six,mean_add]
  rw [v.edge_mean (by decide : (0:Fin 4) < 1),v.edge_mean (by decide : (0:Fin 4) < 2),
    v.edge_mean (by decide : (0:Fin 4) < 3),v.edge_mean (by decide : (1:Fin 4) < 2),
    v.edge_mean (by decide : (1:Fin 4) < 3),v.edge_mean (by decide : (2:Fin 4) < 3),←gaps,six]
  ring

theorem mass_upper : v.mass ≤ center s i q A p + ord p (s.V i)/6 := by
  have he : v.mass ≤ avg (fun e => paired (v.edge e)) :=
    avg_mono fun e _ => sub_le_self _ (v.low_nonneg e)
  have he' : (fun e => paired (v.edge e) 0 + paired (v.edge e) 1 + paired (v.edge e) 2) =
      fun e => six (v.edge e) := by
    funext e
    simp [paired,six]
    ring
  rw [avg_eq,he',v.total] at he
  linarith

end Place
end
end Rudin.Distances.Local
