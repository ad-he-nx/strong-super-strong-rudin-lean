/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.MomentTrace
public import Rudin.FifthProof
public import Rudin.Bridge
public import Rudin.CornerRules

@[expose] public section


/-! A uniform exponential lower bound on the step of a competing
primitive progression, using the second moment rather than only the
number of columns. No spectral input enters this estimate. -/
namespace Rudin
open Real Signs RudinABC
variable {n N : ℕ} {a q : ℤ} {v : ℕ → ℕ}

private theorem log_penalty {m y : ℝ} (hm : 289 ≤ m) (hy : 1 ≤ y) (hu : y ≤ m^2) :
    log y ^ 2 ≤ m/2 := by
  have hp : 0 < m := by linarith
  have h₀ : 0 < √m := by positivity
  have h₁ := Real.sq_sqrt hp.le
  have h₂ : 17 ≤ √m := by nlinarith
  have hw := log_cap (n:=17) (a:=17) (b:=4) (x:=3)
    (by decide) (by decide) (by decide) (by norm_num)
  norm_num only [Nat.cast_ofNat] at hw
  have hh := log_le_sub_one_of_pos (by positivity : 0 < √m/17)
  rw [log_div h₀.ne' (by norm_num)] at hh
  have hl := log_le_log (by linarith : 0 < y) hu
  rw [log_pow] at hl
  have hr : log y ≤ 12/17 * √m := by
    norm_num only [Nat.cast_ofNat] at hl
    linarith only [h₂,hh,hl,hw,Real.log_sqrt hp.le]
  linarith only [h₁,hp,pow_le_pow_left₀ (log_nonneg hy) hr 2]

private theorem moment_solve {x m V : ℝ} (hm : 313 ≤ m) (hx : 6.3*m ≤ x)
    (hv : V^2 ≤ (m+1)/2) (he : m*(7.55*x - 1835) ≤ x^2 + m*V^2) :
    7.4*m-259 < x := by
  by_contra! h
  have hp : 0 ≤ m := by linarith
  have h₁ := mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ x + (7.4*m-259) - 7.55*m by linarith)
  linarith only [h₁,he,mul_le_mul_of_nonneg_left hv hp,hm,
    sq_nonneg (m-313)]

theorem Rival.moment_all (r : Rival n q a v) (hn : 288 ≤ n) :
    7.4*(n:ℝ)-259 < log (q.natAbs:ℝ) := by
  by_cases hu : n < 313
  · have hm : 288 ≤ (n:ℝ) := by exact_mod_cast hn
    linarith only [hm,r.moment_lower hn hu]
  obtain ⟨Q,hQ,h₀,h₁,he⟩ := r.moment_square
  have hq : 0 < q.natAbs := by have := r.step; omega
  have h₂ := log_le_log (by positivity : 0 < (q.natAbs:ℝ))
    (by exact_mod_cast h₁ : (q.natAbs:ℝ) ≤ 4*Q)
  rw [log_mul (by norm_num) (by positivity),show (4:ℝ) = 2^2 by norm_num,log_pow] at h₂
  norm_num only [Nat.cast_ofNat] at h₂
  have hm : 313 ≤ (n:ℝ) := by exact_mod_cast (le_of_not_gt hu)
  have hx : 6.3*(n:ℝ) ≤ log (Q:ℝ) := by
    linarith only [hm,h₂,r.log_lower (le_of_not_gt hu),log_two_lt_d9]
  have hv : 0 < v n := by have := r.rise 0 n (by omega) le_rfl; omega
  have hv' : 2 * v n ≤ (n+1)^2 := by have := pos_bound n; have := r.short; omega
  have hb : log (2*v n:ℝ)^2 ≤ ((n:ℝ)+1)/2 :=
    log_penalty (by linarith) (by exact_mod_cast (show 1 ≤ 2*v n by omega)) (by exact_mod_cast hv')
  exact (moment_solve hm hx hb he).trans_le (log_le_log (by positivity) (by exact_mod_cast h₀))

def momentPower (n : ℕ) := 813 + 16*(n-288)/5

theorem Rival.moment_step (r : Rival n q a v) (hn : 288 ≤ n) :
    10^momentPower n < q.natAbs := by
  have h₁ : log 10 < 2.30260 := by
    rw [show (10:ℝ)=2*5 by norm_num,log_mul (by norm_num) (by norm_num)]
    linarith only [log_two_lt_d9,log_five_lt_d9]
  have hq : (0:ℝ) < q.natAbs := by
    have := r.step
    exact_mod_cast (show 0 < q.natAbs by omega)
  have hm : 288 ≤ (n:ℝ) := by exact_mod_cast hn
  have he : 5 * (momentPower n : ℝ) + 543 ≤ 16 * (n:ℝ) := by
    exact_mod_cast (show 5 * momentPower n + 543 ≤ 16*n by unfold momentPower; omega)
  have hh : (10:ℝ)^momentPower n < (q.natAbs:ℝ) := by
    apply (log_lt_log_iff (by positivity) hq).mp
    rw [log_pow]
    linarith only [hm,he,mul_le_mul_of_nonneg_left h₁.le (Nat.cast_nonneg (α:=ℝ) (momentPower n)),
      r.moment_all hn]
  exact_mod_cast hh

theorem strong_moment (hN : 31033 ≤ N) (hq : 0 < q)
    (hu : q.natAbs ≤ 10^momentPower (QZ N 24 1)) :
    QZ N q a ≤ QZ N 24 1 := by
  have hn : 288 ≤ QZ N 24 1 := (more_iff 287 N).mpr
    (by rw [show pos 287 = 31032 by decide]; omega)
  apply individual_bound hq (by omega)
  intro Q A u hle r
  have := r.moment_step hn
  have := r.step
  omega

theorem jump_moment (hN : 31177 ≤ N) (hj : Jump N) (hq : 0 < q)
    (hu : q.natAbs ≤ 10^momentPower (QZ N 24 1-1)) :
    QZ N q a = QZ N 24 1 ↔ ∃ b : ℕ, 0 < b ∧ q = 24 * (b:ℤ)^2 ∧ a = (b:ℤ)^2 := by
  constructor
  · intro he
    obtain ⟨i,rfl⟩ := (jump_iff N).mp hj
    have hi : 288 ≤ i := by
      have hh : pos 288 ≤ pos i := by rw [show pos 288=31176 by decide]; omega
      exact pos_strict.le_iff_le.mp hh
    rw [reference_count] at he hu
    have h : ∀ ⦃Q A u⦄, Q ≤ q → Rival i Q A u → False := by
      intro Q A u hle r
      have := r.moment_step hi
      have := r.step
      rw [Nat.add_sub_cancel] at hu
      omega
    exact (rigidity_bounded h (by omega) le_rfl hq (by omega : i < QZ (pos i+1) q a)).2
  · rintro ⟨b,hb',rfl,rfl⟩
    exact scaled_count _ _ hb'

end Rudin

/-! Arithmetic witnesses for the sparse interval search.
All four-point and five-point tests below accept finite input data.
The choice of a particular quartet inside a five-set is unrestricted. -/
namespace Rudin.Elliptic

def ZoneHigh (z : Zone) := decide (z ≠ .short)

theorem zoneHigh_sound {n : ℕ} (h : ZoneHigh (zone n) = true) : 152 ≤ n := by
  by_contra! h'
  simp [ZoneHigh,zone,h'] at h

structure FourWitness where
  p : Pattern
  d : ℤ
  mods : List ℕ
  j : ℕ
  plan : Plan

namespace FourWitness
variable (f : FourWitness)

def fits (x y z : ℕ) : Bool :=
  @decide (Aligned f.p f.d x y z) (by unfold Aligned; infer_instance)

def verify (z : Zone) : Bool :=
  decide (f.d ≠ 0) && (!f.plan.high || ZoneHigh z) &&
    f.p.certificate f.mods f.j f.plan z.band f.d

theorem sound {n x y z : ℕ} (hv : f.verify (zone n) = true) (hf : f.fits x y z = true) :
    Banned (zone n).band (152 ≤ n) x y z := by
  simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at hv
  have hh (h : f.plan.high = true) : 152 ≤ n := by
    apply zoneHigh_sound
    simpa [h] using hv.1.2
  exact f.p.certificate_sound hv.1.1 (by simpa [fits] using hf) hh hv.2

end FourWitness

structure FiveWitness where
  p : Pattern
  d : ℤ
  mods : List ℕ
  j : ℕ
  levels : ℕ
  cap : ℕ
  anchor : ℤ
  offset : ℤ

namespace FiveWitness
variable (f : FiveWitness)

def needed : List ℤ :=
  [f.anchor, f.anchor+f.p.a*f.d, f.anchor+f.p.b*f.d,
    f.anchor+f.p.c*f.d, f.anchor+f.offset]

def fits (x y z t : ℕ) : Bool :=
  f.needed.all fun u => decide (u ∈ [0,(x:ℤ),y,z,t])

def verify : Bool :=
  decide (f.d ≠ 0) && f.p.prepared f.mods f.j f.levels f.cap &&
    f.p.kills f.d f.offset f.cap

theorem sound {n l m w x y z t : ℕ} {a q : ℤ} {v : ℕ → ℕ}
    (r : Rival n q a v) (hc : Capped n q a v) (hm : m ≤ n)
    (hw : InBlock v l m w) (hx : InBlock v l m x) (hy : InBlock v l m y)
    (hz : InBlock v l m z) (ht : InBlock v l m t)
    (h₁ : w < x) (h₂ : x < y) (h₃ : y < z) (h₄ : z < t)
    (hv : f.verify = true) (hf : f.fits (x-w) (y-w) (z-w) (t-w) = true) :
    False := by
  simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at hv
  have sel (u : ℤ) (hu : u ∈ f.needed) :
      ∃ i, i ≤ n ∧ (v i:ℤ) = v l + (w:ℤ) + u := by
    have hu' := of_decide_eq_true (List.all_eq_true.mp hf u hu)
    have aux (b : ℕ) (hb : InBlock v l m b) (h : w ≤ b)
        (he : u = ((b-w:ℕ):ℤ)) : ∃ i, i ≤ n ∧ (v i:ℤ) = v l + (w:ℤ) + u := by
      obtain ⟨i,hi,hj,rfl⟩ := hb
      have := r.le hi (hj.trans hm)
      exact ⟨i,hj.trans hm,by omega⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu'
    rcases hu' with h|h|h|h|h
    · exact aux w hw le_rfl (by simp [h])
    · exact aux x hx (by omega) h
    · exact aux y hy (by omega) h
    · exact aux z hz (by omega) h
    · exact aux t ht (by omega) h
  obtain ⟨i,hi,he⟩ := sel f.anchor (by simp [needed])
  have other (d : ℤ) (h : f.anchor+d ∈ f.needed) :
      ∃ k, k ≤ n ∧ (v k:ℤ) = v i + d := by
    obtain ⟨k,hk,hk'⟩ := sel _ h
    exact ⟨k,hk,by omega⟩
  have o : Occurs n v f.p i f.d :=
    ⟨hi,hv.1.1,other _ (by simp [needed]),other _ (by simp [needed]),
      other _ (by simp [needed])⟩
  exact o.ban_fifth r hc (f.p.prepared_sound hv.1.2) hv.2 (other _ (by simp [needed]))

end FiveWitness
end Rudin.Elliptic

/-! A finite alternative to scanning every step. A table consists only of
witnesses. The rules, arithmetic tests and exhaustive search are derived
from that table. There is no separate soundness assumption on its entries. -/
namespace Rudin.Elliptic

structure Ledger where
  fours : List FourWitness
  fives : List FiveWitness

namespace Ledger
variable (s : Ledger)

def rules : Rules where
  four x y z := strongerRules.four x y z && s.fours.all fun f => !(f.fits x y z)
  five x y z t := s.fives.all fun f => !(f.fits x y z t)

def verify (z : Zone) : Bool :=
  s.fours.all (fun f => f.verify z) && s.fives.all FiveWitness.verify

def run (z : Zone) := s.verify z && z.band.check s.rules.accept

theorem legal {n l m : ℕ} {a q : ℤ} {v : ℕ → ℕ}
    (hc : Profile.Comparison) (r : Rival n q a v) (hm : m ≤ n)
    (hd : (zone n).band.Dense v l m) (hs : s.verify (zone n) = true) :
    Legal s.rules v l m := by
  rw [verify,Bool.and_eq_true] at hs
  constructor
  · intro w x y z hw hx hy hz h₁ h₂ h₃
    simp only [rules,Bool.and_eq_true,List.all_eq_true,Bool.not_eq_true']
    refine ⟨(r.corners_legal (by have := r.step; omega) l m hm).four
      w x y z hw hx hy hz h₁ h₂ h₃,?_⟩
    intro f hf
    apply Bool.eq_false_iff.mpr
    intro h
    apply allowed_block hc r hm hd hw hx hy hz h₁ h₂ h₃
    exact f.sound (List.all_eq_true.mp hs.1 f hf) h
  · intro w x y z t hw hx hy hz ht h₁ h₂ h₃ h₄
    simp only [rules,List.all_eq_true,Bool.not_eq_true']
    intro f hf
    apply Bool.eq_false_iff.mpr
    intro h
    exact f.sound r (r.capped hc) hm hw hx hy hz ht h₁ h₂ h₃ h₄
      (List.all_eq_true.mp hs.2 f hf) h

theorem exclude {n : ℕ} (hc : Profile.Comparison) (hl : 12 ≤ n) (hu : n < 313)
    (hs : s.run (zone n) = true) : Excluded n := by
  rw [run,Bool.and_eq_true] at hs
  intro q a v r
  exact finite_exclude hl hu _ hs.2 r fun _ _ hm hd => s.legal hc r hm hd hs.1

def zones : List Zone := [.short,.medium,.w214,.w226,.w244,.w265]

def replay (tables : Zone → Ledger) := zones.all fun z => (tables z).run z

theorem checked (tables : Zone → Ledger) (h : replay tables = true) (z : Zone) :
    (tables z).run z = true :=
  List.all_eq_true.mp h z (by cases z <;> decide)

def certificates (hc : Profile.Comparison) (tables : Zone → Ledger) (h : replay tables = true) :
    Certificates where
  rules z := (tables z).rules
  replay z := by
    have hh := checked tables h z
    rw [run,Bool.and_eq_true] at hh
    exact hh.2
  arithmetic n _ _ _ r _ _ _ _ hm hd := by
    have hh := checked tables h (zone n)
    rw [run,Bool.and_eq_true] at hh
    exact (tables (zone n)).legal hc r hm hd hh.1

end Ledger
end Rudin.Elliptic


#check Rudin.Elliptic.Ledger.legal
#check Rudin.Elliptic.Ledger.exclude
#check Rudin.Elliptic.Ledger.certificates
#print axioms Rudin.Elliptic.zoneHigh_sound
#print axioms Rudin.Elliptic.FourWitness.sound
#print axioms Rudin.Elliptic.FiveWitness.sound
#print axioms Rudin.Elliptic.Ledger.checked
#print axioms Rudin.Elliptic.Ledger.legal
#print axioms Rudin.Elliptic.Ledger.exclude
#print axioms Rudin.Elliptic.Ledger.certificates

#check Rudin.Rival.moment_all
#check Rudin.Rival.moment_step
#check Rudin.strong_moment
#check Rudin.jump_moment
#print axioms Rudin.Rival.moment_all
#print axioms Rudin.Rival.moment_step
#print axioms Rudin.strong_moment
#print axioms Rudin.jump_moment
