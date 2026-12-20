/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.SpanFold
public import Pivot.WindowHypotheses

@[expose] public section


/-! The inclusive analogue of Smith's Pivot.WindowPrefix argument.
Kravatskiy's standalone rank-one test suffices at the unchanged stride.
The two inputs concern finite lists and explicitly bounded steps. -/
namespace Rudin.Span
open RudinABC Finset
variable {n q a : ℕ} {v : ℕ → ℕ}

/-- The inclusive early search, with the lower endpoint changed to 20001.
The variable n counts gaps. Its list therefore has n+1 positions. -/
def Inclusive : Prop :=
  ∀ (n q a : ℕ), 12 ≤ n → n ≤ 20 → 20001 ≤ q → q ≤ 2^7500 →
    0 < a → q.Coprime a → 8 ∣ q →
    ∀ z : Fin (n+1) → ℕ, StrictMono z → z 0 = 0 →
    (∀ i, z i ≤ pos n) → (∀ i, IsSquare (q*z i+a)) → False

theorem short (early : Inclusive) (r : Rival n q a v)
    (lo : 12 ≤ n) (hi : n ≤ 20) (dv : 8 ∣ q) (cap : q ≤ 2^3200) : False := by
  apply early n q a lo hi (step_floor r)
    (cap.trans (Nat.pow_le_pow_right (by decide) (by decide)))
    (by have := r.positive; omega) (coprime r) dv (fun i => v i.val)
  · intro i j h
    exact r.rise _ _ h (by omega)
  · exact r.start
  · intro i
    exact (r.le (by omega) le_rfl).trans r.short
  · intro i
    exact natural_hit r (by omega)

set_option maxHeartbeats 1500000 in
theorem stride : ∀ t : Fin 219, 21 ≤ t.val → pos t.val < 90*(t.val-19) := by
  decide +kernel

/-- All 21 selected marks may include the very last allowed hit. -/
theorem window (test : RudinWindow.Default) (r : Rival n q a v)
    (lo : 21 ≤ n) (hi : n ≤ 218) (dv : 8 ∣ q)
    (floor : 4*10^23 ≤ q) (cap : q ≤ 2^3200) : False := by
  let f (i : ℕ) := (v i:ℤ) - 90*i
  obtain ⟨j,hj,mx⟩ := Finset.exists_max_image (range (n+1)) f ⟨0,mem_range.mpr (by omega)⟩
  have hj' : j ≤ n := Nat.le_of_lt_succ (mem_range.mp hj)
  have size : j+20 ≤ n := by
    have e := mx 0 (mem_range.mpr (by omega))
    simp only [f,r.start,Nat.cast_zero,mul_zero,sub_zero] at e
    have w : v j < 90*(n-19) :=
      ((r.le hj' le_rfl).trans r.short).trans_lt (stride ⟨n,by omega⟩ lo)
    omega
  let s (i : Fin 21) := v (j+i.val) - v j
  have inc (i : Fin 21) : v j ≤ v (j+i.val) := r.le (by omega) (by omega)
  apply test q (q*v j+a) floor cap (by have := r.positive; omega)
    ((Nat.coprime_mul_left_add_right _ _ _).mpr (coprime r)) (Or.inr dv) s
  · intro i k lt
    have h := r.rise (j+i.val) (j+k.val) (by have := Fin.lt_def.mp lt; omega) (by omega)
    have h₀ := inc i
    unfold s
    omega
  · exact Nat.sub_self _
  · intro i
    have e := mx (j+i.val) (mem_range.mpr (by omega))
    unfold f at e
    unfold s
    omega
  · intro i
    unfold s
    rw [←add_assoc,←mul_add,Nat.sub_add_cancel (inc i)]
    exact natural_hit r (by omega)

end Rudin.Span
