module

public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Data.List.Basic
public import Mathlib.Algebra.Ring.Int.Parity
public import Mathlib.RingTheory.Int.Basic
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Bounded integer tests for the two odd-multiplier hypotheses

The mathematical criteria are those of descent.md and elementary.py.
Generate divisors in pairs up to the integer square root. Repetitions
are harmless. Test a possible duplication by homogeneous cross equality
against the surviving primitive positive pairs.
-/

set_option autoImplicit false
namespace RudinEC.SmallSat

variable {n x z U V b c d : ℤ}

/-- The duplicate when n is square does not affect universal tests. -/
def factors (n : ℤ) : List ℤ :=
  ((List.range (n.natAbs.sqrt + 1)).filter
    (fun j : ℕ => decide (0 < (j : ℤ) ∧ (j : ℤ) ∣ n))).flatMap
    (fun j : ℕ => [(j : ℤ), n / (j : ℤ)])

private lemma cofactor_pos {k : ℤ} (hn : 0 < n) (hx : 0 < x) (e : n = x*k) : 0 < k := by
  apply lt_of_not_ge
  intro bad
  exact (not_le_of_gt hn) (by rw [e]; exact mul_nonpos_of_nonneg_of_nonpos hx.le bad)

/-- Both orientations are needed when the requested divisor exceeds the square root. -/
theorem mem_factors (hn : 0 < n) : x ∈ factors n ↔ 0 < x ∧ x ∣ n := by
  rw [factors, List.mem_flatMap]
  constructor
  · rintro ⟨j, hj, mem⟩
    obtain ⟨pos, dv⟩ := of_decide_eq_true (List.mem_filter.mp hj).2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | e
    · exact ⟨pos, dv⟩
    obtain ⟨k, hk⟩ := dv
    have kp := cofactor_pos hn pos hk
    rw [hk, Int.mul_ediv_cancel_left _ pos.ne'] at e
    rw [e]
    exact ⟨kp, j, hk.trans (mul_comm _ _)⟩
  rintro ⟨hx, dx⟩
  have small (a : ℤ) (p : 0 < a) (d : a ∣ n) (s : a.natAbs ≤ n.natAbs.sqrt) :
      a.natAbs ∈ (List.range (n.natAbs.sqrt + 1)).filter
        (fun j : ℕ => decide (0 < (j : ℤ) ∧ (j : ℤ) ∣ n)) := by
    refine List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.lt_succ_iff.mpr s), ?_⟩
    rw [decide_eq_true_eq, Int.natCast_natAbs, abs_of_pos p]
    exact ⟨p, d⟩
  obtain ⟨k, hk⟩ := dx
  have kp := cofactor_pos hn hx hk
  have e : n.natAbs = x.natAbs * k.natAbs := by rw [hk, Int.natAbs_mul]
  rcases Nat.le_sqrt_of_eq_mul e with s | s
  · exact ⟨x.natAbs, small x hx ⟨k, hk⟩ s, by simp [Int.natCast_natAbs, abs_of_pos hx]⟩
  refine ⟨k.natAbs, small k kp ⟨x, hk.trans (mul_comm _ _)⟩ s, ?_⟩
  have eq : n / (k.natAbs : ℤ) = x := by
    rw [Int.natCast_natAbs, abs_of_pos kp, hk, mul_comm x k,
      Int.mul_ediv_cancel_left _ kp.ne']
  exact List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl eq.symm)))

def square (a : ℤ) : Bool :=
  decide (0 ≤ a ∧ a.natAbs.sqrt * a.natAbs.sqrt = a.natAbs)

theorem square_iff : square x = true ↔ IsSquare x := by
  rw [square, decide_eq_true_eq]
  constructor
  · rintro ⟨hx, h⟩
    have s : IsSquare x.natAbs := ⟨_, h.symm⟩
    simpa only [Int.natCast_natAbs, abs_of_nonneg hx] using Int.isSquare_natCast_iff.mpr s
  rintro ⟨r, rfl⟩
  refine ⟨mul_self_nonneg _, ?_⟩
  rw [Int.natAbs_mul, Nat.sqrt_eq]

def squareFactors (n : ℤ) := (factors n).filter square

lemma mem_squareFactors (hn : 0 < n) :
    x ∈ squareFactors n ↔ (0 < x ∧ x ∣ n) ∧ IsSquare x := by
  rw [squareFactors, List.mem_filter, mem_factors hn, square_iff]

/-- All three integers are normalized to use positive targets when 0 < U < V. -/
structure Divides (U V x z : ℤ) : Prop where
  first : x ∣ U*V
  middle : x + U*z ∣ U*(V-U)
  last : x + V*z ∣ V*(V-U)

/-- Saturation at the distinguished quartet point. -/
def satCheck (b c d U V : ℤ) : Bool :=
  (factors (U*V)).all (fun a => decide (
    a + U ∣ U*(V-U) ∧ a + V ∣ V*(V-U) ∧
    square (b*c*a) = true ∧ square (b*d*(a+U)) = true ∧ square (c*d*(a+V)) = true →
    a = b*c))

theorem satCheck_sound (hu : 0 < U) (hv : U < V) (ok : satCheck b c d U V = true)
    (pos : 0 < x) (divs : Divides U V x 1)
    (s₀ : IsSquare (b*c*x)) (s₁ : IsSquare (b*d*(x+U))) (s₂ : IsSquare (c*d*(x+V))) :
    x = b*c := by
  have mem : x ∈ factors (U*V) :=
    (mem_factors (mul_pos hu (hu.trans hv))).mpr ⟨pos, divs.first⟩
  rw [satCheck, List.all_eq_true] at ok
  have h := of_decide_eq_true (ok x mem)
  exact h ⟨by simpa using divs.middle, by simpa using divs.last,
    square_iff.mpr s₀, square_iff.mpr s₁, square_iff.mpr s₂⟩

structure Candidate (U V x z : ℤ) : Prop where
  xpos : 0 < x
  zpos : 0 < z
  zlt : z < V-U
  primitive : Int.gcd x z = 1
  divs : Divides U V x z
  sqx : IsSquare x
  sqz : IsSquare z
  sqs : IsSquare (x+U*z)
  sqt : IsSquare (x+V*z)

/-- Here s is the middle shifted numerator itself, not its square root. -/
def extraChecks (U V x s : ℤ) : Bool :=
  let z := (s-x)/U
  let t := x + V*z
  decide (U ∣ s-x ∧ 0 < z ∧ z < V-U ∧ Int.gcd x z = 1 ∧
    t ∣ V*(V-U) ∧ square z = true ∧ square t = true)

def initial (U V : ℤ) : List (ℤ × ℤ) :=
  let ss := squareFactors (U*(V-U))
  (squareFactors (U*V)).flatMap fun a =>
    (ss.filter (extraChecks U V a)).map fun s => (a,(s-a)/U)

theorem mem_initial (hu : 0 < U) (hv : U < V) :
    (x,z) ∈ initial U V ↔ Candidate U V x z := by
  have p := mul_pos hu (hu.trans hv)
  have q := mul_pos hu (sub_pos.mpr hv)
  simp only [initial, List.mem_flatMap, List.mem_map, List.mem_filter, Prod.mk.injEq,
    mem_squareFactors p, mem_squareFactors q, extraChecks, decide_eq_true_eq, square_iff]
  constructor
  · rintro ⟨a, ⟨⟨ha, da⟩, sa⟩, s, ⟨⟨⟨_, ds⟩, ss⟩,
      dv, hz, lz, gcd, dt, sz, st⟩, ea, ez⟩
    subst a
    subst z
    have e : x + U*((s-x)/U) = s := by
      rw [mul_comm U, Int.ediv_mul_cancel dv]
      omega
    exact ⟨ha, hz, lz, gcd, ⟨da, by rw [e]; exact ds, dt⟩, sa, sz, by rw [e]; exact ss, st⟩
  intro h
  have pos : 0 < x + U*z := add_pos h.xpos (mul_pos hu h.zpos)
  refine ⟨x, ⟨⟨h.xpos, h.divs.first⟩, h.sqx⟩, x+U*z,
    ⟨⟨⟨pos, h.divs.middle⟩, h.sqs⟩, ?_⟩, rfl, ?_⟩
  · rw [add_sub_cancel_left, Int.mul_ediv_cancel_left _ hu.ne']
    exact ⟨dvd_mul_right _ _, h.zpos, h.zlt, h.primitive, h.divs.last, h.sqz, h.sqt⟩
  rw [add_sub_cancel_left, Int.mul_ediv_cancel_left _ hu.ne']

/-- Homogeneous duplication with comparison to a reduced candidate.
No divisions by either coordinate enter this comparison. -/
def edge (U V : ℤ) (p q : ℤ × ℤ) : Bool :=
  decide ((p.1*p.1-U*V*p.2*p.2)^2 * q.2 =
    4*p.1*p.2*(p.1+U*p.2)*(p.1+V*p.2)*q.1)

def survivors (U V : ℤ) : ℕ → List (ℤ × ℤ)
  | 0 => initial U V
  | k+1 =>
    let l := survivors U V k
    l.filter fun p => l.any (edge U V p)

/-- Zero rounds requires no initial candidates. At every larger round
a point must also have a surviving double from the preceding round. -/
def freeCheck (U V : ℤ) (rounds : ℕ) : Bool :=
  decide (survivors U V rounds = [])

/-- The shape-only input. The same certificate covers all allowed
translations, scales and signs of the progression step. -/
def pairCheck (b c d : ℤ) (rounds : ℕ) : Bool :=
  let U := b*(d-c)
  let V := c*(d-b)
  satCheck b c d U V && freeCheck U V rounds

end RudinEC.SmallSat
