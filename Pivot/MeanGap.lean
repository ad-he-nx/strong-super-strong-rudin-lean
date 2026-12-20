module

public import Pivot.MeanSpread

@[expose] public section

/-! Below total 3/2 any positive extra order isolates the edge. -/
set_option autoImplicit false
noncomputable section
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Beal.Cyclic.Fiber
open Real RudinPivot
open scoped Classical
namespace RudinMean

def shortOrZero (v : ℝ) : Prop := v = 0 ∨ 1 ≤ v

lemma shortOrZero.nn {u : ℝ} (h : shortOrZero u) : 0 ≤ u :=
  h.elim (fun e => e.ge) (fun g => zero_le_one.trans g)

lemma shortOrZero.add {u v : ℝ} (hu : shortOrZero u) (hv : shortOrZero v) :
    shortOrZero (u+v) := by
  rcases hu with e|h
  · rwa [e,zero_add]
  exact Or.inr (h.trans (le_add_of_nonneg_right hv.nn))

lemma width_gap {u v w t : ℝ}
    (hu : shortOrZero u) (hv : shortOrZero v) (hw : shortOrZero w)
    (small : u+v+w < 3/2) (pos : 1 ≤ u+v+w) :
    1 ≤ width (u+t) (v+t) (w+t) := by
  have low₀ : low (u+t) (v+t) (w+t) ≤ u+t := min_le_left ..
  have low₁ : low (u+t) (v+t) (w+t) ≤ v+t :=
    (min_le_right ..).trans (min_le_left ..)
  unfold width
  rcases hu with a|a
  · linarith only [pos,a,low₀]
  rcases hv with b|b
  · linarith only [pos,b,low₁]
  linarith only [a,b,small,hw.nn]

variable {q L : ℕ} {D : Data q L} {p : Nat.Primes} {d : Idx → Ext p}

lemma extra_edges (hd : D.Roots d) (hp : p.val ≠ 2)
    {r : Idx → Idx → ℝ} {t : ℝ}
    (hr : ∀ i j, i ≠ j → shortOrZero (r i j))
    (hx : padVal (D.u d) = (r 0 1 + r 2 3) + t)
    (hy : padVal (D.v d) = (r 0 2 + r 1 3) + t)
    (hz : padVal (D.t d) = (r 0 3 + r 1 2) + t)
    (pos : 1 ≤ sixSum r) :
    D.Score d (-(2/3)*sixSum r) := by
  by_cases big : 3/2 ≤ sixSum r
  · exact (hd.charged hp).mono (by linarith only [big,show 0 ≤ D.w d from width_nn ..])
  have gap : 1 ≤ D.w d := by
    unfold Data.w spread
    rw [hx,hy,hz]
    exact width_gap ((hr 0 1 (by decide)).add (hr 2 3 (by decide)))
      ((hr 0 2 (by decide)).add (hr 1 3 (by decide)))
      ((hr 0 3 (by decide)).add (hr 1 2 (by decide))) (not_le.mp big) pos
  obtain ⟨a,b,c⟩ := hd.loss (show 1+2*dy p.val = 1 by simp [dy,hp])
  exact (moderate hp a b c (D.sum d) gap).mono (by linarith only [pos])

/-- A deliberately chosen payment, with its upper bound retained. -/
def Covers (D : Data q L) (d : Idx → Ext p) : Prop :=
  ∃ f : Sign → ℝ, (∀ s, D.Score (flip d s) (f s) ∧
    f s ≤ 0.01546 * D.w (flip d s)) ∧ 16 * g D p ≤ ∑ s, f s

lemma Covers.change {s : Sign} (h : Covers D (flip d s)) : Covers D d := by
  obtain ⟨f,b,c⟩ := h
  refine ⟨fun t => f ((twist s).symm t), ?_, ?_⟩
  · intro t
    simpa only [RudinPivot.flip_flip,Equiv.apply_symm_apply] using b ((twist s).symm t)
  rwa [Equiv.sum_comp]

lemma Covers.flat (h : ∀ s, D.Score (flip d s) (g D p)) (cap : g D p ≤ 0) :
    Covers D d := by
  refine ⟨fun _ => g D p, fun s => ⟨h s,?_⟩,?_⟩
  · linarith only [cap,show 0 ≤ D.w (flip d s) from width_nn ..]
  simp

end RudinMean
