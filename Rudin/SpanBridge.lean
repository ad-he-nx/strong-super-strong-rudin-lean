/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.SpanWindow
public import Rudin.SpanFar
public import Pivot.WindowJoin

@[expose] public section


/-! No invocation of a theorem about strict improvement is made.
PS3, M4, M5 and PS5AfterM5 are Smith's selected-mark inequalities.
They are discharged in SpanFinal by the proved statements in Pivot. -/
namespace Rudin.Span
open RudinABC
variable {n q a : ℕ} {v : ℕ → ℕ}

theorem roots (r : Rival n q a v) (dv : 8 ∣ q) :
    RudinWindow.OddHits q a (fun i : Fin (n+1) => v i.val) := by
  intro i
  have h := natural_hit r (i:=i.val) (by omega)
  obtain ⟨x,hx⟩ := IsSquare.exists_sq _ h
  have o := one_mod r (by omega : 2 ∣ q) (i:=i.val) (by omega)
  rw [hx] at o
  have ho : x%2 = 1 := by
    by_contra h'
    have h2 : 2 ∣ x := by omega
    have d2 : 2 ∣ x^2 := dvd_pow h2 (by decide)
    omega
  exact ⟨x,by omega,Nat.odd_iff.mpr ho,hx⟩

theorem profiles (early : Inclusive) (test : RudinWindow.Default)
    (avg : RudinWindow.PS3) (rank : RudinWindow.M4)
    (price : RudinWindow.M5) (det : RudinWindow.PS5AfterM5) :
    EvenRows := by
  intro n q a v lo dv r
  by_cases long : 1999 ≤ n
  · exact far r long
  let z (i : Fin (n+1)) := v i.val
  have zmono : StrictMono z := by
    intro i j h
    exact r.rise _ _ h (by omega)
  have thin (i : Fin (n+1)) : 8*z i < 3*(n+1)^2 :=
    (Nat.mul_le_mul_left 8 ((r.le (by omega : i.val ≤ n) le_rfl).trans r.short)).trans_lt
      (pos_bound n)
  have first (i : Fin (n+1)) (h : i.val = 0) : z i = 0 := by
    simp only [z,h,r.start]
  have hq : 0 < q := by have := r.step; omega
  have ha : 0 < a := by have := r.positive; omega
  have neq : q ≠ 24 := by have := r.other; omega
  have cp := coprime r
  have odd := roots r dv
  have ml : 13 ≤ n+1 := by omega
  have mh : n+1 ≤ 1999 := by omega
  by_cases late : 220 ≤ n+1
  · have u := price _ q a late mh hq ha cp neq dv z zmono thin odd
    obtain ⟨S,hS,ps,ineq⟩ := det _ q a late mh hq ha cp neq dv z zmono thin odd first u
    exact RudinWindow.conflict late mh hS ps ineq
      (avg _ q a ml mh hq ha cp z zmono thin odd)
  have cap := (RudinWindow.bits hq
    (avg.sharp _ q a ml (by omega) hq ha cp z zmono thin odd)).le
  by_cases little : n ≤ 20
  · exact short early r lo little dv cap
  have minstep := RudinWindow.step_of_support hq dv
    (rank _ q a (by omega) (by omega) hq ha cp neq dv z zmono thin odd)
  exact window test r (by omega) (by omega) dv minstep cap

end Rudin.Span
