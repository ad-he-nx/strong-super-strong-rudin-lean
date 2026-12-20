module

public import Pivot.CompanionResidue
public import Pivot.CompanionSpacing
public import Pivot.CompanionCentered
public import Pivot.CompanionProjection
public import Pivot.Joined

@[expose] public section

/-!
The all-step claim (C) and its application to an arbitrary strict competitor.
The height inequality is used only in the second theorem.
-/
set_option autoImplicit false
noncomputable section
open RudinsConjecture RudinPivotTransfer

namespace RudinCompanion
open RudinShort

theorem large_gap {K N q a : ℕ} (hq : 0 < q) (ha : 0 < a) (cop : q.Coprime a)
    (size : Q N q a = K) (many : 2000 ≤ K) (width : 8*N < 3*K^2) :
    q = 24 ∨ 3.6*((K:ℝ)-1) < Real.log (q:ℝ) := by
  by_cases ne : q = 24
  · exact Or.inl ne
  right
  apply lt_of_not_ge
  intro cap
  have large := modulus_min hq cop size many width ne
  obtain ⟨m,h,d,b⟩ := bands many
  obtain ⟨n,mono,hit⟩ := positions size
  have square (i : Fin K) : ∃ x : ℕ, q*n i+a=x^2 := IsSquare.exists_sq _ (hit i).2
  let r : Row K N q a := {
    many := many
    width := by omega
    step := hq
    start := ha
    cop := cop
    n := n
    x := fun i => Classical.choose (square i)
    mono := mono
    bound := fun i => (hit i).1
    hit := fun i => Classical.choose_spec (square i)
  }
  have count : m ≤ q.primeFactors.card :=
    le_of_not_gt fun lt => (b.below lt).not_ge (full_count r large width)
  exact projection_impossible r b width count (support_cut r b (r.total.trans_le cap))

end RudinCompanion

namespace RudinsConjecture
open RudinCompanion

theorem strict_small_hits_of_data (height : RudinPivot.DataEstimate)
    {N q a : ℕ} (hN : 6 ≤ N) (good : IsNontrivial q a)
    (strict : Q N 24 1 < Q N q a) : Q N q a ≤ 1999 := by
  by_contra! above
  let K := Q N q a
  have many : 2000 ≤ K := above
  have width : 8*N < 3*K^2 :=
    lt_of_not_ge fun ge => strict.not_ge (canonical_rank N K ge)
  have gap := (large_gap good.1 good.2.1 good.2.2.1 (N:=N) rfl many width).resolve_left
    (different good.2.2.1 strict)
  obtain ⟨n,mono,hit,_,short⟩ := short_five (q:=q) (a:=a) hN rfl strict
  have hL : 0 < n 4 - n 0 := Nat.sub_pos_of_lt (mono (show (0:Fin 5) < 4 by decide))
  have length : n 4 - n 0 ≤ 2*K := by unfold K; omega
  have base : (2000:ℝ) ≤ K := by exact_mod_cast many
  have span : ((n 4 - n 0 : ℕ) : ℝ) ≤ 2*(K:ℝ) := by exact_mod_cast length
  have p := RudinPivot.pivot_of_estimate height n q a good mono hit
  have up := upper hL p (t:=((K:ℝ)-2000)/2048)
    (by linarith only [base]) (by linarith only [span])
  change 3.6*((K:ℝ)-1) < Real.log (q:ℝ) at gap
  linarith only [up,base,gap]

end RudinsConjecture
