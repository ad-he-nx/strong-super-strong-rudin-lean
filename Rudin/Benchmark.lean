/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import RudinABC.Statements
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Data.Finset.Sort

@[expose] public section


/-! Exact enumeration of the benchmark hits. All hit numbers in this module
are zero based. Thus `pos n` is the paper's H_{n+1}. -/
namespace Rudin
open RudinABC

def root (i : ℕ) := 3 * i + 1 + i % 2

def pos (i : ℕ) := root i ^ 2 / 24

@[simp] theorem pos_zero : pos 0 = 0 := by decide

theorem root_sq (i : ℕ) : 24 * pos i + 1 = root i ^ 2 := by
  have h : root i ^ 2 % 24 = 1 := by
    obtain ⟨k, hk⟩ : ∃ k, i = 4*k + i%4 := ⟨i/4,by omega⟩
    have hm : i%4 < 4 := Nat.mod_lt _ (by decide)
    generalize he : i%4 = j at hk hm
    rw [show root i = 12*k + 1 + 3*j + j%2 by unfold root; omega]
    interval_cases j <;> ring_nf <;> omega
  unfold pos
  omega

theorem pos_strict : StrictMono pos := by
  intro i j h
  have hlt : root i < root j := by unfold root; omega
  nlinarith [root_sq i, root_sq j]

theorem root_of_unit {r : ℕ} (h₂ : r % 2 ≠ 0) (h₃ : r % 3 ≠ 0) :
    ∃ i, r = root i := by
  refine ⟨r/3, ?_⟩
  unfold root
  omega

theorem square_as_nat {x : ℤ} (h : IsSquare x) : ∃ r : ℕ, (r : ℤ)^2 = x := by
  obtain ⟨z,hz⟩ := h
  exact ⟨z.natAbs, by rw [Int.natCast_natAbs,sq_abs,pow_two,hz]⟩

theorem int_root_sq (i : ℕ) : (24 : ℤ) * pos i + 1 = (root i : ℤ)^2 := by
  exact_mod_cast root_sq i

theorem reference_hit (z : ℤ) :
    IsSquare (24*z+1) ↔ ∃ i : ℕ, z = (pos i : ℤ) := by
  constructor
  · intro h
    obtain ⟨r, hr⟩ := square_as_nat h
    have hu (p : ℕ) (hp : p = 2 ∨ p = 3) : r % p ≠ 0 := by
      intro he
      obtain ⟨k, rfl⟩ := Nat.dvd_of_mod_eq_zero he
      rcases hp with rfl | rfl <;> push_cast at hr <;> ring_nf at hr <;> omega
    obtain ⟨i, rfl⟩ := root_of_unit (hu 2 (Or.inl rfl)) (hu 3 (Or.inr rfl))
    exact ⟨i, by linarith [int_root_sq i]⟩
  · rintro ⟨i,rfl⟩
    exact ⟨root i, by rw [int_root_sq,pow_two]⟩

theorem more_iff (i N : ℕ) : i < QZ N 24 1 ↔ pos i < N := by
  constructor
  · intro h
    by_contra! hle
    have hs : squareIndices N 24 1 ⊆ (Finset.range i).image pos := by
      intro j hj
      obtain ⟨hj,hs⟩ := (mem_squareIndices _ _ _ _).mp hj
      obtain ⟨k,hk⟩ := (reference_hit _).mp hs
      have hkj : j = pos k := by exact_mod_cast hk
      subst j
      exact Finset.mem_image.mpr ⟨k,Finset.mem_range.mpr
        (pos_strict.lt_iff_lt.mp (hj.trans_le hle)),rfl⟩
    have hc := (Finset.card_le_card hs).trans Finset.card_image_le
    rw [Finset.card_range] at hc
    exact (not_lt.mpr hc) h
  · intro h
    have hs : (Finset.range (i+1)).image pos ⊆ squareIndices N 24 1 := by
      intro j hj
      obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hj
      exact (mem_squareIndices _ _ _ _).mpr
        ⟨(pos_strict.monotone (Nat.le_of_lt_succ (Finset.mem_range.mp hk))).trans_lt h,
        (reference_hit _).mpr ⟨k,rfl⟩⟩
    have hc := Finset.card_le_card hs
    rw [Finset.card_image_of_injective _ pos_strict.injective, Finset.card_range] at hc
    exact hc

theorem reference_count (i : ℕ) : QZ (pos i + 1) 24 1 = i + 1 := by
  have h := (more_iff i (pos i+1)).mpr (by omega)
  have hl : pos i < pos (i+1) := pos_strict (Nat.lt_succ_self i)
  have hu : ¬ i+1 < QZ (pos i + 1) 24 1 := by rw [more_iff]; omega
  omega

/-- This uses signed k, including the second pentagonal branch. -/
def Jump (N : ℕ) : Prop := ∃ k : ℤ, (N : ℤ) = 1 + k*(3*k-1)/2

theorem jump_iff (N : ℕ) : Jump N ↔ ∃ i, N = pos i + 1 := by
  constructor
  · rintro ⟨k,hk⟩
    have he : 2 * (k*(3*k-1)/2) = k*(3*k-1) := by
      rcases (show ∃ u : ℤ, k=2*u ∨ k=2*u+1 from ⟨k/2,by omega⟩) with ⟨u,rfl|rfl⟩ <;>
        ring_nf <;> omega
    have hs : IsSquare (24*((N:ℤ)-1)+1) := by
      refine ⟨6*k-1, ?_⟩
      nlinarith
    obtain ⟨i,hi⟩ := (reference_hit _).mp hs
    exact ⟨i,by omega⟩
  · rintro ⟨i,rfl⟩
    have hi := int_root_sq i
    rcases (show ∃ k : ℕ, i=2*k ∨ i=2*k+1 from ⟨i/2,by omega⟩) with ⟨k,rfl|rfl⟩
    · refine ⟨-(k:ℤ), ?_⟩
      rw [show root (2*k) = 6*k+1 by unfold root; omega] at hi
      push_cast at *
      ring_nf at *
      omega
    · refine ⟨(k:ℤ)+1, ?_⟩
      rw [show root (2*k+1) = 6*k+5 by unfold root; omega] at hi
      push_cast at *
      ring_nf at *
      omega

/-- Starting at a later benchmark hit strictly increases the span of ≥3 hits. -/
theorem later_strict {i j : ℕ} (hi : 0 < i) (hj : 2 ≤ j) :
    pos i + pos j < pos (i+j) := by
  have ha := root_sq i
  have hb := root_sq j
  have hc := root_sq (i+j)
  unfold root at ha hb hc
  rcases (show i%2=0 ∨ i%2=1 by omega) with x|x <;>
    rcases (show j%2=0 ∨ j%2=1 by omega) with y|y <;>
    first | rw [show (i+j)%2=0 by omega] at hc | rw [show (i+j)%2=1 by omega] at hc
  all_goals
    rw [x] at ha
    rw [y] at hb
    nlinarith [Nat.mul_le_mul hi hj, Nat.mul_le_mul_left j hi, Nat.mul_le_mul_left i hj]

theorem pos_lt_sq {n : ℕ} (hn : 2 ≤ n) : pos n < n^2 := by
  have h : root n ≤ 4*n := by unfold root; omega
  nlinarith [root_sq n, Nat.pow_le_pow_left h 2]

theorem pos_bound (n : ℕ) : 8 * pos n < 3 * (n+1)^2 := by
  have h : root n ≤ 3*n+2 := by unfold root; omega
  nlinarith [root_sq n, Nat.pow_le_pow_left h 2]

end Rudin
