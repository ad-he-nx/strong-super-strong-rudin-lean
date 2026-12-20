/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Chain

@[expose] public section


/-! Rigid shortest spans at steps 1 and 24. -/
namespace Rudin
open RudinABC
variable {n : ℕ} {a q : ℤ} {v : ℕ → ℕ}

theorem Chain.stepOne (c : Chain n 1 a v) : n^2 ≤ v n := by
  obtain ⟨x,hx⟩ := square_as_nat c.first
  have H (i : ℕ) (hi : i ≤ n) : ∃ y : ℕ, x+i ≤ y ∧ (y:ℤ)^2 = (v i:ℤ)+a := by
    induction i with
    | zero => exact ⟨x,by omega,by simpa [c.start] using hx⟩
    | succ i ih =>
      obtain ⟨r, hr, hsq⟩ := ih (by omega)
      obtain ⟨y,hy⟩ := square_as_nat (c.hit _ hi)
      rw [one_mul] at hy
      have hv := c.rise i (i+1) (by omega) hi
      have hry : r < y := by
        by_contra! h
        have hle : (y:ℤ)^2 ≤ (r:ℤ)^2 := by exact_mod_cast Nat.pow_le_pow_left h 2
        omega
      exact ⟨y,by omega,hy⟩
  obtain ⟨y,hr,hy⟩ := H n le_rfl
  have hr' : (x:ℤ)+n ≤ y := by exact_mod_cast hr
  have : (n:ℤ)^2 ≤ v n := by nlinarith [mul_nonneg (Int.natCast_nonneg x) (Int.natCast_nonneg n)]
  exact_mod_cast this

theorem unit_square {z : ℤ} (h : IsSquare z) (hc : IsCoprime z 24) :
    ∃ i : ℕ, z = 24 * (pos i : ℤ)+1 := by
  obtain ⟨r, hr⟩ := square_as_nat h
  obtain ⟨s,t,ht⟩ := hc
  have hu (p : ℕ) (hp : p=2 ∨ p=3) : r%p ≠ 0 := by
    intro he
    obtain ⟨k, rfl⟩ := Nat.dvd_of_mod_eq_zero he
    rw [← hr] at ht
    rcases hp with rfl|rfl <;> push_cast at ht <;> ring_nf at ht <;> omega
  obtain ⟨i,rfl⟩ := root_of_unit (hu 2 (Or.inl rfl)) (hu 3 (Or.inr rfl))
  exact ⟨i,hr.symm.trans (int_root_sq i).symm⟩

theorem Chain.step24 (c : Chain n 24 a v) (hc : IsCoprime a 24)
    (hn : 2 ≤ n) (hv : v n ≤ pos n) : a = 1 ∧ v n = pos n := by
  obtain ⟨k, ha⟩ := unit_square c.first hc
  have H (i : ℕ) (hi : i ≤ n) : pos (k+i) ≤ pos k + v i := by
    induction i with
    | zero => simp
    | succ i ih =>
      have hi' := ih (by omega)
      have hr := c.rise i (i+1) (by omega) hi
      have hs := c.hit _ hi
      rw [ha,show 24*(v (i+1):ℤ)+(24*pos k+1)=24*((pos k:ℤ)+v (i+1))+1 by ring] at hs
      obtain ⟨j,hj⟩ := (reference_hit _).mp hs
      have hj' : pos k + v (i+1) = pos j := by exact_mod_cast hj
      have hjk : k+i < j := pos_strict.lt_iff_lt.mp (by omega)
      rw [hj']
      exact pos_strict.monotone (by omega)
  have hl := H n le_rfl
  have hk : k = 0 := by
    by_contra! he
    have := later_strict (Nat.pos_of_ne_zero he) hn
    omega
  subst k
  simp at ha hl
  exact ⟨ha,le_antisymm hv hl⟩

/-- Only these positive, coprime, off-benchmark chains can obstruct a theorem
at the (n+1)-st hit. All indices up to n are used, including index zero. -/
structure Rival (n : ℕ) (q a : ℤ) (v : ℕ → ℕ) : Prop extends Chain n q a v where
  many : 4 ≤ n
  step : 1 < q
  positive : 0 < a
  primitive : IsCoprime a q
  other : q ≠ 24
  short : v n ≤ pos n

def Excluded (n : ℕ) : Prop := ∀ ⦃q a v⦄, Rival n q a v → False

theorem primitive_rigidity (h : ¬ Rival n q a v) (hn : 4 ≤ n)
    (c : Chain n q a v) (hq : 0 < q) (hc : IsCoprime a q)
    (hv : v n ≤ pos n) : q = 24 ∧ a = 1 ∧ v n = pos n := by
  by_cases h24 : q = 24
  · subst q; exact ⟨rfl,c.step24 hc (by omega) hv⟩
  have hq' : 1 < q := by
    by_contra! hle
    have he : q = 1 := by omega
    subst q
    exact (pos_lt_sq (show 2 ≤ n by omega)).not_ge (c.stepOne.trans hv)
  have ha : 0 < a := by
    obtain ⟨x,hx⟩ := square_as_nat c.first
    have hnn := sq_nonneg (x:ℤ)
    by_contra! hle
    have h0 : a = 0 := by omega
    have h1 := Int.isCoprime_iff_gcd_eq_one.mp hc
    rw [h0] at h1
    simp at h1
    omega
  exact (h ⟨c,hn,hq',ha,hc,h24,hv⟩).elim

/-- A sharp form, valid without a squarefree hypothesis. If a window
achieves (n+1) hits by position H_{n+1}, there is no slack at either end. -/
theorem rigidity_divisor (h : ∀ ⦃Q A u⦄, Q ∣ q → Rival n Q A u → False) (hn : 4 ≤ n)
    {N : ℕ} (hN : N ≤ pos n + 1) (hq : 0 < q) (hc : n < QZ N q a) :
    N = pos n + 1 ∧ ∃ b : ℕ, 0 < b ∧ q = 24 * (b:ℤ)^2 ∧ a = (b:ℤ)^2 := by
  obtain ⟨s,w,hl,c⟩ := extract hc
  obtain ⟨b,g,Q,A,u,hb,hg,hQ,hcop,cu,hq',ha',hw⟩ := c.compress hq
  have hw' := hw n le_rfl
  have hlt : u n ≤ g * u n := Nat.le_mul_of_pos_left _ hg
  have hm : u n ≤ pos n := by omega
  have hdvd : Q ∣ q := by rw [hq']; exact dvd_mul_of_dvd_left (dvd_mul_right Q _) _
  obtain ⟨hQ24,hA1,hu⟩ := primitive_rigidity (fun r => h hdvd r) hn cu hQ hcop hm
  subst Q A
  have hu0 : 0 < u n := by
    rw [hu,← pos_zero]
    exact pos_strict (by omega)
  have hg1 : g = 1 := by
    have h : g*u n ≤ 1*u n := by omega
    have := Nat.le_of_mul_le_mul_right h hu0
    omega
  subst g
  simp only [one_mul,mul_one,Nat.cast_one] at hw' hq' ha'
  have hs : s = 0 := by omega
  simp only [hs,Nat.cast_zero,mul_zero,zero_add] at ha'
  exact ⟨by omega,b,hb,hq',ha'⟩

theorem rigidity_bounded (h : ∀ ⦃Q A u⦄, Q ≤ q → Rival n Q A u → False) (hn : 4 ≤ n)
    {N : ℕ} (hN : N ≤ pos n + 1) (hq : 0 < q) (hc : n < QZ N q a) :
    N = pos n + 1 ∧ ∃ b : ℕ, 0 < b ∧ q = 24 * (b:ℤ)^2 ∧ a = (b:ℤ)^2 := by
  exact rigidity_divisor (fun _ _ _ hd r => h (Int.le_of_dvd hq hd) r) hn hN hq hc

theorem rigidity (h : Excluded n) (hn : 4 ≤ n)
    {N : ℕ} (hN : N ≤ pos n + 1) (hq : 0 < q) (hc : n < QZ N q a) :
    N = pos n + 1 ∧ ∃ b : ℕ, 0 < b ∧ q = 24 * (b:ℤ)^2 ∧ a = (b:ℤ)^2 :=
  rigidity_bounded (fun _ _ _ _ r => h r) hn hN hq hc

end Rudin
