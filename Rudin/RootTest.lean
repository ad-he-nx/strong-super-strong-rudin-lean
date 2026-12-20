/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.FourColumns

@[expose] public section


/-! A direct finite test at any specified modulus. Every operation in
the test is on natural numbers. The proof of completeness uses both
compression of the root interval and reduction of the initial root. -/
namespace Rudin.Test
open RudinABC

def square (m : ℕ) := Nat.sqrt m * Nat.sqrt m == m
def hits (n q b : ℕ) : ℕ :=
  (List.range (pos n + 1)).countP fun i => square (q*i+b^2)

theorem square_iff (m : ℕ) : square m = true ↔ IsSquare m := by
  rw [square,beq_iff_eq]
  constructor
  · intro h
    exact ⟨_,h.symm⟩
  · rintro ⟨x,rfl⟩
    rw [Nat.sqrt_eq]

theorem hits_eq (n q b : ℕ) : hits n q b = QZ (pos n+1) q ((b:ℤ)^2) := by
  unfold hits QZ
  rw [List.countP_eq_length_filter,←List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  congr 1
  ext i
  rw [List.mem_toFinset,List.mem_filter,List.mem_range,mem_squareIndices,square_iff,
    ←RudinABC.isSquare_intNatCast_iff,Nat.cast_add,Nat.cast_mul,Nat.cast_pow]

def row (n q : ℕ) : Bool :=
  if 4 ≤ n ∧ 4 ≤ columns q ∧ n < slots q then
    (List.range q).all fun b =>
      if 0 < b ∧ Nat.gcd (b^2) q = 1 then decide (hits n q b ≤ n) else true
  else true

def atStep (q : ℕ) := (List.range (slots q)).all (fun n => row n q)

variable {n q : ℕ}

theorem row_of_excluded (hq : 840 ≤ q)
    (he : ∀ (a : ℤ) (v : ℕ → ℕ), ¬ Rival n q a v) : row n q = true := by
  unfold row
  split
  next hc =>
    apply List.all_eq_true.mpr
    intro b _
    split
    next hb =>
      apply decide_eq_true
      rw [hits_eq]
      by_contra! hbad
      obtain ⟨s,w,hl,c⟩ := extract hbad
      have hcp : IsCoprime ((b:ℤ)^2 + (q:ℤ)*s) q := by
        have hh : IsCoprime ((b:ℤ)^2) q := by
          rw [Int.isCoprime_iff_gcd_eq_one]
          simpa [Int.gcd_def] using hb.2
        obtain ⟨x,y,hxy⟩ := hh
        exact ⟨x,y-x*s,by linarith⟩
      apply he _ w
      refine ⟨c,hc.1,by omega,?_,?_,by omega,by omega⟩
      · have := hb.1; positivity
      · simpa only [add_comm,mul_comm] using hcp
    · rfl
  · rfl

theorem row_reject {a d : ℤ} {v : ℕ → ℕ} (r : Rival n d a v) (hn : n < slots d.natAbs) :
    row n d.natAbs = false := by
  obtain ⟨b,u,hb,hb',r',_⟩ := r.reduce_root
  have hc : Nat.gcd (b^2) d.natAbs = 1 := by
    simpa [Int.gcd_def] using Int.isCoprime_iff_gcd_eq_one.mp r'.primitive
  rw [row,ite_eq_left (And.intro r.many (And.intro r.four_columns hn))]
  apply Bool.eq_false_iff.mpr
  intro h
  have hh := List.all_eq_true.mp h b (List.mem_range.mpr hb')
  rw [ite_eq_left (And.intro hb hc),decide_eq_true_eq,hits_eq,
    Int.natAbs_of_nonneg (by have := r.step; omega : 0 ≤ d)] at hh
  exact r'.many_hits.not_ge hh

theorem step_iff (hq : 840 ≤ q) :
    atStep q = true ↔ ∀ (n : ℕ) (a : ℤ) (v : ℕ → ℕ), ¬ Rival n q a v := by
  constructor
  · intro h n a v r
    obtain ⟨m,_,hm,h'⟩ := r.shortest_prefix
    have hu := row_reject h' hm
    rw [Int.natAbs_natCast] at hm hu
    exact Bool.false_ne_true (hu.symm.trans (List.all_eq_true.mp h m (List.mem_range.mpr hm)))
  · intro he
    apply List.all_eq_true.mpr
    intro n _
    exact row_of_excluded hq (he n)

theorem all_steps : (∀ q : ℕ, 840 ≤ q → atStep q = true) ↔ SpanLaw := by
  constructor
  · intro h n _ q a v r
    have hh := four_min (by have := r.step; omega : 0 < q.natAbs) r.four_columns
    apply (step_iff hh).mp (h _ hh) n a v
    rwa [Int.natAbs_of_nonneg (by have := r.step; omega : 0 ≤ q)]
  · intro h q hq
    apply (step_iff hq).mpr
    exact fun n _ _ r => h n r.many r

end Rudin.Test
