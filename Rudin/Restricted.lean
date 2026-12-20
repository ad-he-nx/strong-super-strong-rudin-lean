/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Spacing

@[expose] public section


/-! Unconditional strong bounds for restricted steps, and a reduction of
eventual extremality to a polynomial bound on the step of primitive rivals. -/
namespace Rudin
open RudinABC
variable {n N : ℕ} {a q : ℤ} {v : ℕ → ℕ}

theorem Rival.million (r : Rival n q a v) (hn : 144 ≤ n) : 1921920 ≤ q := by
  have hq : 0 < q := by have := r.step; omega
  have ht := Int.natAbs_pos.mpr hq.ne'
  have hcap := (r.residues hn).trans (residue_le_capacity q.natAbs ht a (by
    rw [Int.natAbs_of_nonneg hq.le]; exact r.primitive))
  obtain ⟨i,hi⟩ := capacity_pow q.natAbs
  have hl : 8 ≤ i := by
    by_contra! h
    have hu : 2^i ≤ 128 := Nat.pow_le_pow_right (by decide : 0<2) (show i ≤ 7 by omega)
    omega
  have h256 : 256 ≤ capacity q.natAbs := by rw [hi]; exact Nat.pow_le_pow_right (by decide : 0 < 2) hl
  have h := fourth_exact q.natAbs ht
  have := Nat.pow_le_pow_left h256 4
  omega

/-- Each power gives an explicit lower bound. -/
def factor (L : ℕ) := 2^L * (2^L)^(2^L)

theorem Rival.every_power (r : Rival n q a v) (hn : 144 ≤ n) (L : ℕ) :
    (n+1)^L ≤ factor L * q.natAbs := by
  have hq : 0 < q := by have := r.step; omega
  have ht := Int.natAbs_pos.mpr hq.ne'
  have h := (r.residues hn).trans (residueCount_le_two_pow q.natAbs ht a (by
    rw [Int.natAbs_of_nonneg hq.le]; exact r.primitive))
  calc
    _ ≤ (2 * omegaFactor q.natAbs)^L := Nat.pow_le_pow_left h L
    _ = 2^L * omegaFactor q.natAbs ^ L := mul_pow _ _ _
    _ ≤ _ := by
      unfold factor
      rw [mul_assoc]
      exact Nat.mul_le_mul_left _ (omegaFactor_pow_le _ _ ht)

/-- For any particular target length it suffices to rule out steps no larger
than the step of the proposed progression. -/
theorem individual_bound (hq : 0 < q) (hN : 6 ≤ N)
    (h : ∀ ⦃Q A u⦄, Q ≤ q → Rival (QZ N 24 1) Q A u → False) :
    QZ N q a ≤ QZ N 24 1 := by
  have hk : 4 ≤ QZ N 24 1 := (more_iff 3 N).mpr (by rw [show pos 3 = 5 by decide]; omega)
  have hl : N ≤ pos (QZ N 24 1) :=
    le_of_not_gt fun hlt => (lt_irrefl _) ((more_iff _ _).mpr hlt)
  by_contra! hc
  have := (rigidity_bounded h hk (Nat.le_succ_of_le hl) hq hc).1
  omega

theorem strong_bounded (hN : 7741 ≤ N) (hq : 0 < q) (hb : q < 1921920) :
    QZ N q a ≤ QZ N 24 1 := by
  apply individual_bound hq (by omega)
  intro Q A u hle r
  have hn : 144 ≤ QZ N 24 1 := (more_iff 143 N).mpr
    (by rw [show pos 143 = 7740 by decide]; omega)
  have := r.million hn
  omega

theorem jump_bounded (hN : 7813 ≤ N) (hj : Jump N) (hq : 0 < q) (hb : q < 1921920) :
    QZ N q a = QZ N 24 1 ↔ ∃ b : ℕ, 0 < b ∧ q = 24 * (b:ℤ)^2 ∧ a = (b:ℤ)^2 := by
  constructor
  · intro he
    obtain ⟨i,rfl⟩ := (jump_iff N).mp hj
    have hi : 144 ≤ i := by
      have hh : pos 144 ≤ pos i := by rw [show pos 144=7812 by decide]; omega
      exact pos_strict.le_iff_le.mp hh
    rw [reference_count] at he
    have h : ∀ ⦃Q A u⦄, Q ≤ q → Rival i Q A u → False := by
      intro Q A u hle r
      have := r.million hi
      omega
    exact (rigidity_bounded h (by omega) le_rfl hq (by omega : i < QZ (pos i+1) q a)).2
  · rintro ⟨b,hb',rfl,rfl⟩
    exact scaled_count _ _ hb'

/-- The extra exponent in every_power absorbs any fixed coefficient. -/
theorem Rival.bounded_hits (r : Rival n q a v) (hn : 144 ≤ n) (C B : ℕ)
    (hp : q.natAbs ≤ C * (n+1)^B) : n+1 ≤ factor (B+1)*C := by
  have h := (r.every_power hn (B+1)).trans (Nat.mul_le_mul_left _ hp)
  rw [pow_succ',← mul_assoc] at h
  exact Nat.le_of_mul_le_mul_right h (by positivity)

/-- Unconditional. For every fixed polynomial step envelope in N, the
benchmark beats or ties all progressions under it once N is large enough. -/
theorem strong_polynomial (C B : ℕ) :
    ∃ N₀ : ℕ, ∀ (N : ℕ) (q a : ℤ), N₀ ≤ N → 0 < q → q.natAbs ≤ C*N^B →
      QZ N q a ≤ QZ N 24 1 := by
  let T := factor (2*B+1)*C + 144
  refine ⟨max 6 (pos T+1), ?_⟩
  intro N q a hN hq hp
  have hT : T < QZ N 24 1 := (more_iff T N).mpr (by omega)
  apply individual_bound hq (by omega)
  intro Q A u hQ r
  have hq' := r.step
  have hn : 144 ≤ QZ N 24 1 := by unfold T at hT; omega
  have hl : N ≤ pos (QZ N 24 1) := le_of_not_gt fun hlt => (lt_irrefl _) ((more_iff _ _).mpr hlt)
  have hsq : N ≤ (QZ N 24 1+1)^2 := by
    have := pos_bound (QZ N 24 1)
    omega
  have hpoly : Q.natAbs ≤ C * (QZ N 24 1+1)^(2*B) := by
    rw [pow_mul]
    exact (show Q.natAbs ≤ q.natAbs by omega).trans
      (hp.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hsq B)))
  have := r.bounded_hits hn C (2*B) hpoly
  unfold T at hT
  omega

end Rudin
