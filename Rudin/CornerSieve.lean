/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.ExtraClasses

@[expose] public section


/-! A finite squareclass sieve. The kernel checks all local computations.
A table entry with d=e=1 is the direct descent. The other entry is the
one for translation by the point of abscissa ij. -/
namespace Rudin.Corners

def pairs : List (ℕ × ℕ) :=
  [(1,2),(1,3),(1,4),(1,5),(1,6),(1,8),(1,9),(2,3),(2,7),(3,5),(3,7)]

def residues (m : ℕ) : List ℕ :=
  ((List.range m).map fun x => x^2%m).eraseDups

def localTest (i j d e m : ℕ) : Bool :=
  let sq := residues m
  let f := third d e
  sq.any fun x => sq.any fun y =>
    (x.gcd y).gcd m == 1 &&
    (sq.any fun u => (d*x+i^2*y)%m == (e*u)%m) &&
    (sq.any fun t => (d*x+j^2*y)%m == (f*t)%m)

private theorem mem_residues (x : ℕ) {m : ℕ} (hm : 0 < m) :
    x^2%m ∈ residues m := by
  apply List.mem_eraseDups.mpr
  exact List.mem_map.mpr ⟨x%m,List.mem_range.mpr (Nat.mod_lt _ hm),(Nat.mod_modEq x m).pow 2⟩

theorem passed {d e r s u t i j m : ℕ} (hm : 0 < m) (hc : (d*r^2).Coprime (s^2))
    (hu : d*r^2+i^2*s^2 = e*u^2) (ht : d*r^2+j^2*s^2 = third d e*t^2) :
    localTest i j d e m = true := by
  unfold localTest
  refine List.any_eq_true.mpr ⟨_,mem_residues r hm,List.any_eq_true.mpr
    ⟨_,mem_residues s hm,?_⟩⟩
  simp only [Bool.and_eq_true,beq_iff_eq,List.any_eq_true]
  refine ⟨⟨?_,_,mem_residues u hm,?_⟩,_,mem_residues t hm,?_⟩
  · let g := (r^2%m).gcd (s^2%m)
    have h₀ := Nat.gcd_dvd_left g m
    have h₁ := Nat.gcd_dvd_right g m
    have ha := ((Nat.mod_modEq (r^2) m).dvd_iff h₁).mp (h₀.trans (Nat.gcd_dvd_left _ _))
    have hb := ((Nat.mod_modEq (s^2) m).dvd_iff h₁).mp (h₀.trans (Nat.gcd_dvd_right _ _))
    exact (Nat.Coprime.of_dvd (dvd_mul_of_dvd_right ha d) hb hc).eq_one_of_dvd dvd_rfl
  · have hh : d*r^2+i^2*s^2 ≡ e*u^2 [MOD m] := by rw [hu]
    exact (((Nat.mod_modEq _ _).mul_left d).add ((Nat.mod_modEq _ _).mul_left (i^2))).trans
      (hh.trans ((Nat.mod_modEq _ _).mul_left e).symm)
  · have hh : d*r^2+j^2*s^2 ≡ third d e*t^2 [MOD m] := by rw [ht]
    exact (((Nat.mod_modEq _ _).mul_left d).add ((Nat.mod_modEq _ _).mul_left (j^2))).trans
      (hh.trans ((Nat.mod_modEq _ _).mul_left (third d e)).symm)

def divisors (n : ℕ) := (List.range (n+1)).filter fun x =>
  decide (x ∣ n ∧ ¬ 4 ∣ x ∧ ¬ 9 ∣ x ∧ ¬ 25 ∣ x)

theorem mem_divisors {n d : ℕ} (hn : 0 < n) (hd : d ∣ n) (hs : Squarefree d) :
    d ∈ divisors n := by
  apply List.mem_filter.mpr
  refine ⟨List.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd hn hd)),decide_eq_true ?_⟩
  exact ⟨hd,fun h => (by decide : ¬ IsUnit (2:ℕ)) (hs 2 h),
    fun h => (by decide : ¬ IsUnit (3:ℕ)) (hs 3 h),
    fun h => (by decide : ¬ IsUnit (5:ℕ)) (hs 5 h)⟩

def good (i j d e : ℕ) : Prop :=
  let c := Nat.sqrt (i*j/d)
  let E := e/i
  let z := Nat.sqrt (E*(i+j))
  d = 1 ∧ e = 1 ∨
    0 < c ∧ d*c^2 = i*j ∧ e = i*E ∧ third d e*c^2 = j*E ∧ E*(i+j) = z^2 ∧
    (c = 1 ∨ i = 1 ∧ j ≤ 9)

instance (i j d e : ℕ) : Decidable (good i j d e) := by unfold good; dsimp; infer_instance

def certify (i j : ℕ) :=
  (divisors (i*j)).all fun d =>
    (divisors (i*(j^2-i^2))).all fun e =>
      decide (good i j d e) || !(localTest i j d e 16 && localTest i j d e 9 &&
        localTest i j d e 25)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem table : (pairs.all fun p => certify p.1 p.2) = true := by decide +kernel

theorem side_bounds {i j : ℕ} (hp : (i,j) ∈ pairs) :
    0 < i ∧ i ≤ 3 ∧ i < j ∧ j ≤ 9 := by
  have hh : (pairs.all fun p =>
    decide (0 < p.1 ∧ p.1 ≤ 3 ∧ p.1 < p.2 ∧ p.2 ≤ 9)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp hh _ hp)

theorem classified {M N i j : ℕ} (hm : 0 < M) (hn : 0 < N)
    (hp : (i,j) ∈ pairs) (hc : M.Coprime N) (h : IsSquare (M*N*(M+i^2*N)*(M+j^2*N))) :
    ∃ d e r s u t : ℕ, M = d*r^2 ∧ N = s^2 ∧ M+i^2*N = e*u^2 ∧
      M+j^2*N = third d e*t^2 ∧ good i j d e := by
  obtain ⟨hi,_,hij,_⟩ := side_bounds hp
  obtain ⟨d,e,r,s,u,t,hd,he,fd,fe,hr,hs,hu,ht⟩ := split_classes hm hn hij hc h
  refine ⟨d,e,r,s,u,t,hr,hs,hu,ht,?_⟩
  rw [hr,hs] at hc hu ht
  have h₁ := List.all_eq_true.mp table _ hp
  have h₂ := List.all_eq_true.mp h₁ d (mem_divisors (by nlinarith) hd fd)
  have h₃ := List.all_eq_true.mp h₂ e (mem_divisors
    (mul_pos hi (Nat.sub_pos_of_lt (Nat.pow_lt_pow_left hij (by decide : 2 ≠ 0)))) he fe)
  change (decide (good i j d e) || !(localTest i j d e 16 && localTest i j d e 9 &&
    localTest i j d e 25)) = true at h₃
  simpa only [passed (by decide : 0 < 16) hc hu ht,passed (by decide : 0 < 9) hc hu ht,
    passed (by decide : 0 < 25) hc hu ht,Bool.and_self,Bool.not_true,Bool.or_false,
    decide_eq_true_eq] using h₃

end Rudin.Corners
