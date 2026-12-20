/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.SpanFinal
public import Rudin.EarlyScales
public import Pivot.OddMiddleFinal
public import Pivot.OddSevenUpper

@[expose] public section


/-! A direct proof from 220 hits on. We use both parity-specific
inequalities of Smith so no descent beyond this range, finite
arithmetic search or small-length hypothesis occurs in the result. -/
namespace Rudin.Span
open RudinABC
variable {n q a : ℕ} {v : ℕ → ℕ}

theorem large_row (r : Rival n q a v) (lo : 219 ≤ n) (kind : Odd q ∨ 8 ∣ q) :
    False := by
  by_cases long : 1999 ≤ n
  · exact far r long
  let z (i : Fin (n+1)) := v i.val
  have sm : StrictMono z := by
    intro i j h
    exact r.rise _ _ h (by omega)
  have th (i : Fin (n+1)) : 8*z i < 3*(n+1)^2 :=
    (Nat.mul_le_mul_left 8 ((r.le (by omega : i.val ≤ n) le_rfl).trans r.short)).trans_lt
      (pos_bound n)
  have zero (i : Fin (n+1)) (h : i.val = 0) : z i = 0 := by
    simp only [z,h,r.start]
  have hq : 1 < q := by have := r.step; omega
  have ha : 0 < a := by have := r.positive; omega
  have neq : q ≠ 24 := by have := r.other; omega
  have cp := coprime r
  have ml : 220 ≤ n+1 := by omega
  have mh : n+1 ≤ 1999 := by omega
  rcases kind with odd | dv
  · have good : RudinsConjecture.IsNontrivial q a :=
      ⟨by omega,ha,cp,by intro eq; have e := congrArg Prod.fst eq; simp at e; omega⟩
    have hits (i : Fin (n+1)) : IsSquare (q*z i+a) := natural_hit r (by omega)
    obtain ⟨S,hS,ps,det⟩ := RudinOddMiddle.lower _ q a ml mh hq ha cp odd z sm th hits zero
    exact (RudinOddSeven.odd_marks_upper RudinMean.averaged good odd ml mh z sm th hits).not_ge
      ((RudinWindow.determinant_floor ml mh hS ps).trans det)
  have hits := roots r dv
  have large := RudinMiddle.large _ q a ml mh (by omega) ha cp neq dv z sm th hits
  obtain ⟨S,hS,ps,det⟩ := RudinDet.ps5 _ q a ml mh (by omega) ha cp neq dv z sm th hits zero large
  exact RudinWindow.conflict ml mh hS ps det
    (RudinMean.averaged _ q a (by omega) mh (by omega) ha cp z sm th hits)

theorem excludes (hn : 219 ≤ n) : Excluded n := by
  intro q a v r
  have hq : (q.natAbs:ℤ) = q := Int.natAbs_of_nonneg (by have := r.step; omega)
  have ha : (a.natAbs:ℤ) = a := Int.natAbs_of_nonneg (by have := r.positive; omega)
  have nr : Rival n q.natAbs a.natAbs v := by rwa [hq,ha]
  by_cases even : 2 ∣ q.natAbs
  · obtain ⟨s,u,es,t⟩ := eight_step nr even
    exact large_row t hn (Or.inr es)
  exact large_row nr hn (Or.inl (Nat.odd_iff.mpr (by omega)))

theorem maximum {N : ℕ} (hN : 17877 ≤ N) : Qmax N = QZ N 24 1 :=
  sharp_at (by omega) (excludes ((more_iff 218 N).mpr
    (by rw [show pos 218 = 17876 by decide]; omega)))

theorem scales {N : ℕ} {q a : ℤ} (hN : 18096 ≤ N) (hj : Jump N) (hq : 0 < q) :
    QZ N q a = Qmax N ↔ ∃ b : ℕ, 0 < b ∧ q = 24 * (b:ℤ)^2 ∧ a = (b:ℤ)^2 := by
  rw [maximum (by omega : 17877 ≤ N)]
  constructor
  · intro he
    obtain ⟨i,rfl⟩ := (jump_iff N).mp hj
    have hi : 219 ≤ i := pos_strict.le_iff_le.mp
      (by rw [show pos 219=18095 by decide]; omega)
    rw [reference_count] at he
    exact (rigidity (excludes hi) (by omega) le_rfl hq
      (by omega : i < QZ (pos i+1) q a)).2
  · rintro ⟨b,hb,rfl,rfl⟩
    exact scaled_count _ _ hb

theorem unique {N : ℕ} {q a : ℤ} (hN : 18096 ≤ N) (hj : Jump N) (hq : 0 < q)
    (hs : Squarefree (Int.gcd a q)) :
    QZ N q a = Qmax N ↔ q = 24 ∧ a = 1 :=
  (scales hN hj hq).trans (unscale hs)

end Rudin.Span
