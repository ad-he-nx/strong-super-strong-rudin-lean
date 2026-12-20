module

public import Pivot.SmallSigned
public import Pivot.SmallSatTests
public import Mathlib.Data.List.Dedup

@[expose] public section

/-!
# Finite signed divisor enumeration

Follow the split descent enumeration with U, V and V-U in that order.
Check the two signed products jointly against one of the eight target
pairs. The filter is a parameter. No rational points or local mask
parameters are needed in the arithmetic definitions.
-/

set_option autoImplicit false
namespace RudinEC.SignData

variable {U V B C : ℤ} {a n : ℕ} {f : SignData → Bool}

/-- Bounded trial squares. Including zero makes the specification valid at zero too. -/
def squarefreeCheck (n : ℕ) : Bool :=
  (List.range (n.sqrt + 1)).all fun k => decide (k*k ∣ n → k = 1)

theorem squarefreeCheck_iff : squarefreeCheck n = true ↔ Squarefree n := by
  simp only [squarefreeCheck, List.all_eq_true, List.mem_range, Nat.lt_succ_iff,
    decide_eq_true_eq]
  constructor
  · intro h
    have nz : n ≠ 0 := by
      intro e
      subst n
      exact Nat.zero_ne_one (h 0 (Nat.zero_le _) (dvd_zero _))
    intro k d
    exact Nat.isUnit_iff.mpr (h k (Nat.le_sqrt.mpr
      (Nat.le_of_dvd (Nat.pos_of_ne_zero nz) d)) d)
  intro h k _ d
  exact Nat.isUnit_iff.mp (h k d)

/-- The paired divisor list can have a repeated entry when U is a square.
Avoid running the costly residue test twice for that divisor. -/
def parts (U : ℤ) : List ℕ :=
  let ds := ((SmallSat.factors U).map Int.natAbs).filter squarefreeCheck
  if SmallSat.square U then ds.dedup else ds

theorem mem_parts (hu : 0 < U) :
    a ∈ parts U ↔ Squarefree a ∧ (a:ℤ) ∣ U := by
  have dedup (l : List ℕ) :
      (a ∈ (if SmallSat.square U then l.dedup else l)) ↔ a ∈ l := by
    split <;> simp
  simp only [parts, dedup, List.mem_filter, List.mem_map, squarefreeCheck_iff]
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, sf⟩
    obtain ⟨pos, dvd⟩ := (SmallSat.mem_factors hu).mp hx
    rw [Int.natCast_natAbs, abs_of_pos pos]
    exact ⟨sf, dvd⟩
  rintro ⟨sf, dvd⟩
  have ap : 0 < (a:ℤ) := by exact_mod_cast Nat.pos_of_ne_zero sf.ne_zero
  exact ⟨⟨(a:ℤ), (SmallSat.mem_factors hu).mpr ⟨ap, dvd⟩, by simp⟩, sf⟩

/-- Reject the pair a,b before scanning the third list. The second
gcd tests both remaining pairs. Test the two signs independently. -/
def everyEligible (U V : ℤ) (test : SignData → Bool) : Bool :=
  let bs := parts V
  let cs := parts (V-U)
  (parts U).all fun a =>
    bs.all fun b =>
      if Nat.gcd a b = 1 then
        cs.all fun c =>
          if Nat.gcd (a*b) c = 1 then
            test ⟨a,b,c,1⟩ && test ⟨a,b,c,-1⟩
          else true
      else true

private lemma gcd_guard (a b : ℕ) (q : Bool) :
    (if Nat.gcd a b = 1 then q else true) = true ↔ (a.Coprime b → q = true) := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_cases h : Nat.gcd a b = 1 <;> simp [h]

theorem everyEligible_iff (hu : 0 < U) (hv : U < V) (test : SignData → Bool) :
    everyEligible U V test = true ↔
      ∀ d : SignData, d.eligible U V → test d = true := by
  simp only [everyEligible, List.all_eq_true, mem_parts hu, mem_parts (hu.trans hv),
    mem_parts (sub_pos.mpr hv), gcd_guard, Bool.and_eq_true]
  simp only [Nat.coprime_mul_iff_left]
  constructor
  · intro pass
    rintro ⟨a,b,c,s⟩ e
    simp only [eligible] at e
    obtain ⟨sg, sa, sb, sc, ab, ac, bc, da, db, dc⟩ := e
    have both := pass a ⟨sa,da⟩ b ⟨sb,db⟩ ab c ⟨sc,dc⟩ ⟨ac,bc⟩
    rcases sg with rfl | rfl
    · exact both.1
    exact both.2
  intro pass
  rintro a ⟨sa,da⟩ b ⟨sb,db⟩ ab c ⟨sc,dc⟩ ⟨ac,bc⟩
  exact ⟨pass ⟨a,b,c,1⟩ ⟨Or.inl rfl, sa, sb, sc, ab, ac, bc, da, db, dc⟩,
         pass ⟨a,b,c,-1⟩ ⟨Or.inr rfl, sa, sb, sc, ab, ac, bc, da, db, dc⟩⟩

/-- Four base points in order. Each one occurs without and then with
the distinguished point. The adapter checks the exact pair table. -/
def targets (U V B C : ℤ) : List (ℤ × ℤ) :=
  let W := V-U
  [(1,1), (B,C), (U*V,U), (U*V*B,U*C),
   (-U,-U*W), (-U*B,-U*W*C), (-V,-W), (-V*B,-W*C)]

def hitsTarget (ts : List (ℤ × ℤ)) (d : SignData) : Bool :=
  let x := d.u
  let y := d.v
  ts.any (fun p => SmallSat.square (x*p.1) && SmallSat.square (y*p.2))

theorem hitsTarget_iff (ts : List (ℤ × ℤ)) (d : SignData) :
    hitsTarget ts d = true ↔
      ∃ p ∈ ts, IsSquare (d.u*p.1) ∧ IsSquare (d.v*p.2) := by
  simp only [hitsTarget, List.any_eq_true, Bool.and_eq_true, SmallSat.square_iff]

/-- A known representative needs no call to the residue filter. -/
def accepts (ts : List (ℤ × ℤ)) (f : SignData → Bool) (d : SignData) : Bool :=
  hitsTarget ts d || !(f d)

lemma accepts_iff (ts : List (ℤ × ℤ)) (d : SignData) :
    accepts ts f d = true ↔ (f d = true → hitsTarget ts d = true) := by
  unfold accepts
  cases hitsTarget ts d <;> cases f d <;> decide

/-- Both positivity requirements for the finite divisor lists are checked here. -/
def signCheck (U V B C : ℤ) (f : SignData → Bool) : Bool :=
  decide (0 < U ∧ U < V) && everyEligible U V (accepts (targets U V B C) f)

theorem signCheck_spec :
    signCheck U V B C f = true ↔ (0 < U ∧ U < V) ∧
      ∀ d : SignData, d.eligible U V → f d = true → hitsTarget (targets U V B C) d = true := by
  rw [signCheck, Bool.and_eq_true, decide_eq_true_eq]
  apply and_congr_right
  rintro ⟨hu, hv⟩
  rw [everyEligible_iff hu hv]
  simp only [accepts_iff]

end RudinEC.SignData
