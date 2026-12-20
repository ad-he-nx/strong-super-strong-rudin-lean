/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.First300

@[expose] public section


/-! A cutoff depending on the exact number of hits. The first eight
gaps together cost at least one full block, since we can use the
unrestricted height bound twice. -/
namespace Rudin.Test
open Real Distances

def widthAt (n : ℕ) := pos n / (n/4-1)

def ceilingAt (n : ℕ) :=
  if n < 12 then 10^exponent n else 10^98 * (widthAt n)^273

set_option maxHeartbeats 1500000 in
theorem width_table : ∀ i : Fin 300, 12 ≤ i.val →
    1 ≤ widthAt i.val ∧ widthAt i.val ≤ 461 ∧ (i.val < 152 → widthAt i.val ≤ 239) := by
  decide +kernel

variable {n : ℕ} {a q : ℤ} {v : ℕ → ℕ}

theorem stretch (r : Rival n q a v) (hn : 12 ≤ n) :
    ∃ i, i+4 ≤ n ∧
      (2*(v (i+4)-v i) ≤ widthAt n ∨
       (v (i+4)-v i ≤ widthAt n ∧ v (i+4)-v i ≤ v i)) := by
  let D := widthAt n
  by_contra! h
  have far (i : ℕ) (hi : i+4 ≤ n) : D < 2*(v (i+4)-v i) := (h i hi).1
  have he : D+1 ≤ v 8 := by
    have h₀ := far 0 (by omega)
    have h₄ := far 4 (by omega)
    norm_num at h₀ h₄
    omega
  have hg (j : ℕ) (hj : 8+4*j ≤ n) :
      (j+1)*(D+1) ≤ v (8+4*j) := by
    induction j with
    | zero => simpa using he
    | succ j ih =>
      have hh := ih (by omega)
      have hh' := (h (8+4*j) (by omega)).2
      have hh'' : D+1 ≤ (j+1)*(D+1) := Nat.le_mul_of_pos_left _ (by omega)
      change v (8+4*j+4)-v (8+4*j) ≤ D → _ at hh'
      rw [Nat.succ_mul,show 8+4*(j+1) = 8+4*j+4 by omega]
      omega
  have ht := ((hg (n/4-2) (by omega)).trans (r.le (by omega) le_rfl)).trans r.short
  rw [show n/4-2+1 = n/4-1 by omega,mul_comm] at ht
  exact (Nat.div_lt_iff_lt_mul (by omega : 0 < n/4-1) |>.mp
    (by change D < D+1; omega : pos n/(n/4-1) < D+1)).not_ge ht

theorem adaptive_height (h : SpectralInput) (r : Rival n q a v) (hn : 12 ≤ n) (hu : n < 300) :
    log (q.natAbs:ℝ) < 272.575 * log (widthAt n:ℝ) + 224.14 := by
  obtain ⟨hl,hh,_⟩ := width_table ⟨n,hu⟩ hn
  change 1 ≤ widthAt n at hl
  change widthAt n ≤ 461 at hh
  have hw : (1:ℝ) ≤ widthAt n := by exact_mod_cast hl
  obtain ⟨i,hi,hb⟩ := stretch r hn
  obtain ⟨s,A,hv,he,hp⟩ := window r.toChain (by have := r.step; omega) r.positive r.primitive hi
  have hs := s.pos
  rcases hb with hhalf|⟨hs',hi'⟩
  · have hc := log_le_log (by positivity : 0 < 2*(s.span:ℝ))
      (by exact_mod_cast (show 2*s.span ≤ widthAt n by omega) : 2*(s.span:ℝ) ≤ widthAt n)
    rw [log_mul (by norm_num) (by positivity)] at hc
    have hx := log_le_log (by linarith : 0 < (widthAt n:ℝ))
      (by exact_mod_cast (show widthAt n ≤ 2^9 by omega) : (widthAt n:ℝ) ≤ 2^9)
    rw [log_pow] at hx
    norm_num only [Nat.cast_ofNat] at hx
    linarith only [h.general hv,hc,hx,log_two_gt_d9]
  · have hd : (s.span:ℝ) ≤ widthAt n := by exact_mod_cast (show s.span ≤ widthAt n by omega)
    have hd' := log_le_log (by positivity) hd
    by_cases hq : s.span^2 < q.natAbs
    · have hA := (Nat.mul_le_mul_left q.natAbs (by omega : s.span ≤ v i)).trans_lt hp
      linarith only [h.height.close hv hq hA,hd']
    have hvq := hv.step
    have hq' := log_le_log (by positivity : 0 < (q.natAbs:ℝ))
      (by exact_mod_cast (le_of_not_gt hq) : (q.natAbs:ℝ) ≤ (s.span:ℝ)^2)
    rw [log_pow] at hq'
    norm_num only [Nat.cast_ofNat] at hq'
    linarith only [hq',hd',log_nonneg hw]

theorem adaptive_limit (h : SpectralInput) (r : Rival n q a v) (hu : n < 300) :
    q.natAbs < ceilingAt n := by
  rw [ceilingAt]
  split
  next hn => exact (tight_limit h r).2
  next hn =>
    have hh := adaptive_height h r (by omega) hu
    have hw : (1:ℝ) ≤ widthAt n := by
      exact_mod_cast (width_table ⟨n,hu⟩ (by change 12 ≤ n; omega)).1
    have hp : (0:ℝ) < q.natAbs := by
      exact_mod_cast (show 0 < q.natAbs by have := r.step; omega)
    have hx : (q.natAbs:ℝ) < 10^98*(widthAt n:ℝ)^273 := by
      apply (log_lt_log_iff hp (by positivity)).mp
      rw [log_mul (by positivity) (by positivity),log_pow,log_pow]
      norm_num only [Nat.cast_ofNat]
      have ht : 2.30258 ≤ log 10 := by
        rw [show (10:ℝ) = 2*5 by norm_num,log_mul (by norm_num) (by norm_num)]
        linarith only [log_two_gt_d9,log_five_gt_d9]
      linarith only [hh,log_nonneg hw,ht]
    exact_mod_cast hx

end Rudin.Test
