/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Narrow

@[expose] public section


/-! All the effective exclusions transfer to the quotient of the step
by the full gcd. The gcd may itself contain a nonsquare factor. -/
namespace Rudin
open RudinABC
variable {n N : ℕ} {a q : ℤ} {v : ℕ → ℕ}

def effectiveStep (q a : ℤ) := q.natAbs / Int.gcd a q

theorem effectiveStep_shift (q a t : ℤ) :
    effectiveStep q (q*t+a) = effectiveStep q a := by
  rw [effectiveStep,effectiveStep,add_comm (q*t),Int.gcd_add_mul_left_left]

def CertifiedStep (n d : ℕ) : Prop :=
  d ≤ 20000 ∨ columns d ≤ 4 ∨
  (n < 12 ∧ d ≤ 10^660) ∨ (144 ≤ n ∧ d < 1921920) ∨
  (152 ≤ n ∧ d ≤ 10^(358+3*(n-152))) ∨ (288 ≤ n ∧ d ≤ 10^momentPower n)

theorem CertifiedStep.no_rival (h : CertifiedStep n q.natAbs) (r : Rival n q a v) : False := by
  have hq : (q.natAbs:ℤ) = q := Int.natAbs_of_nonneg (by have := r.step; omega)
  rcases h with h|h|⟨hl,hu⟩|⟨hl,hu⟩|⟨hl,hu⟩|⟨hl,hu⟩
  · exact r.over_twenty.not_ge h
  · have := r.five_columns
    omega
  · exact before12 n r.many hl r (r.short_cap (by omega)
      (by rw [←hq]; exact_mod_cast hu))
  · have := r.million hl
    omega
  · exact (r.mid_exponential hl).not_ge hu
  · exact (r.moment_step hl).not_ge hu

theorem Chain.compress_step (c : Chain n q a v) (hq : 0 < q) :
    ∃ (b g : ℕ) (Q A : ℤ) (u : ℕ → ℕ),
      0 < b ∧ 0 < g ∧ 0 < Q ∧ effectiveStep q a = Q.natAbs ∧ IsCoprime A Q ∧ Chain n Q A u ∧
      q = Q * (b:ℤ)^2 * g ∧ a = A * ((b:ℤ)*g)^2 ∧
      (∀ i, i ≤ n → v i = g * u i) := by
  have hd : 0 < Int.gcd a q := by
    by_contra! hz
    exact hq.ne' (Int.gcd_eq_zero_iff.mp (by omega : Int.gcd a q = 0)).2
  obtain ⟨X,Q,hc,ha,hQ⟩ := Int.exists_gcd_one hd
  have hcop := Int.isCoprime_iff_gcd_eq_one.mpr hc
  obtain ⟨g,b,hg,hb,hgb,hfree⟩ := Nat.sq_mul_squarefree_of_pos hd
  have he : (Int.gcd a q : ℤ) = (b:ℤ)^2*g := by exact_mod_cast hgb.symm
  have hp : 0 < Q := by
    have hpos : (0:ℤ) < Int.gcd a q := by exact_mod_cast hd
    exact pos_of_mul_pos_left (hQ ▸ hq : 0 < Q * (Int.gcd a q : ℤ)) hpos.le
  have H (i : ℕ) (hi : i ≤ n) : ∃ t : ℤ, X+Q*(v i:ℤ) = (g:ℤ)*t^2 := by
    apply (isSquare_sq_mul_squarefree_iff hb hfree _).mp
    rw [← he,show (Int.gcd a q:ℤ)*(X+Q*(v i:ℤ)) =
        Q*(Int.gcd a q:ℤ)*(v i:ℤ) + X*(Int.gcd a q:ℤ) by ring, ← ha,← hQ]
    exact c.hit i hi
  obtain ⟨r, hr⟩ := H 0 (Nat.zero_le _)
  simp only [c.start, Nat.cast_zero, mul_zero, add_zero] at hr
  rw [hr] at hcop
  have hgQ : IsCoprime (g:ℤ) Q := hcop.of_isCoprime_of_dvd_left (dvd_mul_right _ _)
  have hrQ : IsCoprime (r^2) Q := hcop.of_isCoprime_of_dvd_left (dvd_mul_left _ _)
  let u := fun i => v i / g
  have hv (i : ℕ) (hi : i ≤ n) : v i = g * u i := by
    obtain ⟨t,ht⟩ := H i hi
    have hdiv : (g:ℤ) ∣ Q*(v i:ℤ) := ⟨t^2-r^2, by rw [hr] at ht; linarith⟩
    exact (Nat.mul_div_cancel' (Int.natCast_dvd_natCast.mp
      (hgQ.dvd_of_dvd_mul_left hdiv))).symm
  have hquot : effectiveStep q a = Q.natAbs := by
    have hh := congrArg Int.natAbs hQ
    rw [Int.natAbs_mul,Int.natAbs_natCast] at hh
    rw [effectiveStep,hh,Nat.mul_div_cancel _ hd]
  refine ⟨b,g,Q,r^2,u,hb,hg,hp,hquot,hrQ,⟨?_,?_,?_⟩,?_,?_,hv⟩
  · simp [u,c.start]
  · intro i j hij hj
    have ht := c.rise i j hij hj
    rw [hv i (hij.le.trans hj),hv j hj] at ht
    exact Nat.lt_of_mul_lt_mul_left ht
  · intro i hi
    obtain ⟨t,ht⟩ := H i hi
    rw [hr,hv i hi,Nat.cast_mul] at ht
    refine ⟨t, mul_left_cancel₀ (show (g:ℤ) ≠ 0 by omega) ?_⟩
    calc
      _ = (g:ℤ) * r^2 + Q * ((g:ℤ) * (u i:ℤ)) := by ring
      _ = _ := by rw [ht]; ring
  · calc
      _ = _ := hQ
      _ = _ := by rw [he]; ring
  · calc
      _ = _ := ha
      _ = _ := by rw [hr,he]; ring

theorem normalized_rigidity (h : CertifiedStep n (effectiveStep q a)) (hn : 4 ≤ n)
    {N : ℕ} (hN : N ≤ pos n + 1) (hq : 0 < q) (hc : n < QZ N q a) :
    N = pos n + 1 ∧ ∃ b : ℕ, 0 < b ∧ q = 24 * (b:ℤ)^2 ∧ a = (b:ℤ)^2 := by
  obtain ⟨s,w,hl,c⟩ := extract hc
  obtain ⟨b,g,Q,A,u,hb,hg,hQ,he,hcop,cu,hq',ha',hw⟩ := c.compress_step hq
  have hw' := hw n le_rfl
  have hlt : u n ≤ g * u n := Nat.le_mul_of_pos_left _ hg
  have hm : u n ≤ pos n := by omega
  rw [effectiveStep_shift] at he
  rw [he] at h
  obtain ⟨hQ24,hA1,hu⟩ := primitive_rigidity (fun r => h.no_rival r) hn cu hQ hcop hm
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

theorem normalized_bound (hN : 6 ≤ N) (hq : 0 < q)
    (h : CertifiedStep (QZ N 24 1) (effectiveStep q a)) :
    QZ N q a ≤ QZ N 24 1 := by
  have hk : 4 ≤ QZ N 24 1 := (more_iff 3 N).mpr (by rw [show pos 3 = 5 by decide]; omega)
  have hl : N ≤ pos (QZ N 24 1) :=
    le_of_not_gt fun hlt => (lt_irrefl _) ((more_iff _ _).mpr hlt)
  by_contra! hbad
  have := (normalized_rigidity h hk (Nat.le_succ_of_le hl) hq hbad).1
  omega

theorem normalized_scales (hN : 8 ≤ N) (hj : Jump N) (hq : 0 < q)
    (h : CertifiedStep (QZ N 24 1-1) (effectiveStep q a)) :
    QZ N q a = QZ N 24 1 ↔ ∃ b : ℕ, 0 < b ∧ q = 24 * (b:ℤ)^2 ∧ a = (b:ℤ)^2 := by
  constructor
  · intro he
    obtain ⟨i,rfl⟩ := (jump_iff N).mp hj
    have hi : 4 ≤ i := pos_strict.le_iff_le.mp (by rw [show pos 4=7 by decide]; omega)
    rw [reference_count,Nat.add_sub_cancel] at h
    rw [reference_count] at he
    exact (normalized_rigidity h hi le_rfl hq (by omega : i < QZ (pos i+1) q a)).2
  · rintro ⟨b,hb,rfl,rfl⟩
    exact scaled_count _ _ hb

theorem normalized_small (hN : 6 ≤ N) (hq : 0 < q)
    (hl : q.natAbs / Int.gcd a q ≤ 20000) : QZ N q a ≤ QZ N 24 1 :=
  normalized_bound hN hq (Or.inl hl)

theorem normalized_small_jump (hN : 8 ≤ N) (hj : Jump N) (hq : 0 < q)
    (hl : q.natAbs / Int.gcd a q ≤ 20000) :
    QZ N q a = QZ N 24 1 ↔ ∃ b : ℕ, 0 < b ∧ q = 24 * (b:ℤ)^2 ∧ a = (b:ℤ)^2 :=
  normalized_scales hN hj hq (Or.inl hl)

end Rudin

#check Rudin.normalized_bound
#check Rudin.normalized_scales
#check Rudin.normalized_small
#check Rudin.normalized_small_jump
#print axioms Rudin.effectiveStep_shift
#print axioms Rudin.Chain.compress_step
#print axioms Rudin.CertifiedStep.no_rival
#print axioms Rudin.normalized_rigidity
#print axioms Rudin.normalized_bound
#print axioms Rudin.normalized_scales
#print axioms Rudin.normalized_small
#print axioms Rudin.normalized_small_jump
