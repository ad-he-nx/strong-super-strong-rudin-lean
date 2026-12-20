/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.SignIntervals
public import Rudin.SignTail
public import Rudin.Height

@[expose] public section


/-! The sign input of the previous checkpoint is now a theorem. Its linear
growth in the number of hits gives a direct exponential step range, with
no height estimate or finite-height search in either proof. -/
namespace Rudin
open Signs Real RudinABC

variable {n N : ℕ} {a q : ℤ} {v : ℕ → ℕ}

theorem SignData.lower {m Q H : ℕ} (d : SignData m Q H) (hm : 314 ≤ m) :
    7*((m:ℝ)-314)+1984 ≤ log (Q:ℝ) := by
  rcases le_total ((m:ℝ)/2) (Q.primeFactors.card:ℝ) with h|h
  · exact (d.trace hm).many h
  · rcases le_or_gt m 2048 with hu|hu
    · exact (d.intervals hm hu h).elim
    · exact (d.tail hu h).elim

theorem Rival.log_lower (r : Rival n q a v) (hn : 313 ≤ n) :
    7*((n:ℝ)-313)+1984 ≤ log (q.natAbs:ℝ) := by
  obtain ⟨Q,hQ,d⟩ := r.signData (by omega)
  have he := d.lower (by omega)
  push_cast at he
  have hp := d.positive.trans d.large
  have hh := log_le_log (by exact_mod_cast hp : 0 < (Q:ℝ))
    (by exact_mod_cast hQ : (Q:ℝ) ≤ q.natAbs)
  linarith

theorem Rival.sign_lower (r : Rival n q a v) (hn : 313 ≤ n) :
    273.575 * log (width (n+1):ℝ) + 241.89 ≤ log (q.natAbs:ℝ) := by
  have h₁ : 0 < width (n+1) := by unfold width; split <;> omega
  have h₂ : 4*width (n+1) ≤ 7*(n+1)+3 := by unfold width; split <;> omega
  have hm : (314:ℝ) ≤ ((n+1:ℕ):ℝ) := by exact_mod_cast (show 314 ≤ n+1 by omega)
  have h := log_width_bound hm (by exact_mod_cast h₁ : (0:ℝ) < width (n+1))
    (by exact_mod_cast h₂)
  push_cast at hm h
  linarith [r.log_lower hn]

theorem large_exclude (h₅ : FiveInput) (n : ℕ) (hn : 313 ≤ n) : Excluded n := by
  intro q a v r
  exact (r.height (by omega) h₅).not_ge (r.sign_lower hn)

/- No conjectural input. A primitive rival at m = n+1 ≥ 314 hits
must have a step larger than 10^861 times 1000^(m−314). -/
set_option maxRecDepth 8192 in
theorem Rival.exponential (r : Rival n q a v) (hn : 313 ≤ n) :
    10^(861+3*(n-313)) < q.natAbs := by
  have h₁ : log 10 < 2.303 := by
    rw [show (10:ℝ)=2*5 by norm_num,log_mul (by norm_num) (by norm_num)]
    linarith [log_two_lt_d9,log_five_lt_d9]
  have hq : (0:ℝ) < q.natAbs := by
    have := r.step
    exact_mod_cast (show 0 < q.natAbs by omega)
  have hh : (10:ℝ)^(861+3*(n-313)) < (q.natAbs:ℝ) := by
    apply (log_lt_log_iff (by positivity) hq).mp
    rw [log_pow]
    have h₂ : (313:ℝ) ≤ n := by exact_mod_cast hn
    have hh := mul_lt_mul_of_pos_left h₁
      (by positivity : 0 < ((861+3*(n-313):ℕ):ℝ))
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_sub hn] at hh ⊢
    push_cast at hh ⊢
    linarith [r.log_lower hn]
  exact_mod_cast hh

theorem strong_exponential (hN : 36583 ≤ N) (hq : 0 < q)
    (hu : q.natAbs ≤ 10^(861+3*(QZ N 24 1-313))) :
    QZ N q a ≤ QZ N 24 1 := by
  have hn : 313 ≤ QZ N 24 1 := (more_iff 312 N).mpr
    (by rw [show pos 312 = 36582 by decide]; omega)
  apply individual_bound hq (by omega)
  intro Q A u hle r
  have := r.exponential hn
  have := r.step
  omega

theorem jump_exponential (hN : 36896 ≤ N) (hj : Jump N) (hq : 0 < q)
    (hu : q.natAbs ≤ 10^(861+3*(QZ N 24 1-314))) :
    QZ N q a = QZ N 24 1 ↔ ∃ b : ℕ, 0 < b ∧ q = 24 * (b:ℤ)^2 ∧ a = (b:ℤ)^2 := by
  constructor
  · intro he
    obtain ⟨i,rfl⟩ := (jump_iff N).mp hj
    have hi : 313 ≤ i := by
      have hh : pos 313 ≤ pos i := by rw [show pos 313=36895 by decide]; omega
      exact pos_strict.le_iff_le.mp hh
    rw [reference_count] at he hu
    have h : ∀ ⦃Q A u⦄, Q ≤ q → Rival i Q A u → False := by
      intro Q A u hle r
      have := r.exponential hi
      have := r.step
      rw [show i+1-314=i-313 by omega] at hu
      omega
    exact (rigidity_bounded h (by omega) le_rfl hq (by omega : i < QZ (pos i+1) q a)).2
  · rintro ⟨b,hb',rfl,rfl⟩
    exact scaled_count _ _ hb'

theorem eventual_of_five (h₅ : FiveInput) (hN : 36583 ≤ N) : Qmax N = QZ N 24 1 :=
  sharp_at (by omega) (large_exclude h₅ _ ((more_iff 312 N).mpr
    (by rw [show pos 312 = 36582 by decide]; omega)))

theorem scales_of_five (h₅ : FiveInput) (hN : 36896 ≤ N) (hj : Jump N) (hq : 0 < q) :
    QZ N q a = Qmax N ↔ ∃ b : ℕ, 0 < b ∧ q = 24 * (b:ℤ)^2 ∧ a = (b:ℤ)^2 := by
  rw [eventual_of_five h₅ (by omega)]
  constructor
  · intro he
    obtain ⟨i,rfl⟩ := (jump_iff N).mp hj
    have hi : 313 ≤ i := pos_strict.le_iff_le.mp
      (by rw [show pos 313=36895 by decide]; omega)
    rw [reference_count] at he
    exact (rigidity (large_exclude h₅ _ hi) (by omega) le_rfl hq
      (by omega : i < QZ (pos i+1) q a)).2
  · rintro ⟨b,hb',rfl,rfl⟩
    exact scaled_count _ _ hb'

end Rudin
