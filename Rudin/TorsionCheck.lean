/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.TorsionBound

@[expose] public section


namespace Rudin.Elliptic.Split
variable (E : Split) {P : E.Pt}

/-- Successive doublings must stay in the zero-height box. -/
def stays : ℕ → ℤ → ℤ → Bool
  | 0, u, _ => decide (u^3 ≤ E.loss)
  | j+1, u, v =>
    let f := F E.B E.C u v
    let k := K E.B E.C u v
    let g : ℤ := Int.gcd f k
    decide (u^3 ≤ E.loss) && stays j (f/g) (k/g)

theorem stays_of_zero (hp : E.Outer P) (hh : E.height P = 0) (j : ℕ) :
    E.stays j (E.pack hp).u (E.pack hp).v = true := by
  induction j generalizing P with
  | zero => exact decide_eq_true (E.zero_cube hp hh)
  | succ j ih =>
    rw [stays,Bool.and_eq_true]
    refine ⟨decide_eq_true (E.zero_cube hp hh),?_⟩
    have he := ih (E.outer_double hp) (by rw [E.height_double hp,hh,mul_zero])
    rw [E.pack_double hp] at he
    exact he

def rootOf (N r : ℕ) := (r+N/r)/2

theorem rootOf_mem {N s : ℕ} (hn : 0 < N) (hs : Pattern.sq ((s:ℤ)^2-N) = true) :
    ∃ r ∈ Test.divisors N, rootOf N r = s := by
  rw [Pattern.sq_iff,Rat.isSquare_intCast_iff] at hs
  obtain ⟨z,hz⟩ := hs.exists_sq _
  have he : s^2 = z.natAbs^2 + N := by
    have h : (s:ℤ)^2 = (z.natAbs:ℤ)^2 + N := by rw [Int.natAbs_sq]; omega
    exact_mod_cast h
  have ht : z.natAbs < s := by
    by_contra! h
    have := Nat.pow_le_pow_left h 2
    omega
  have hh : N = (s-z.natAbs)*(s+z.natAbs) := by
    rw [Nat.sub_mul,Nat.mul_add,Nat.mul_add,mul_comm z.natAbs s]
    simp only [sq] at he
    omega
  refine ⟨_,Test.divisor_mem hn.ne' (show s-z.natAbs ∣ N from ⟨_,hh⟩),?_⟩
  rw [rootOf,hh,Nat.mul_div_cancel_left _ (by omega)]
  omega

def survives (j w r : ℕ) : Bool :=
  let v := (w:ℤ)^2
  let u := (rootOf (E.C.toNat*w^2) r:ℤ)^2
  decide (E.B*v ≤ u) && Pattern.sq (u-E.B*v) && Pattern.sq (u-E.C*v) && E.stays j u v

def cleanTest (j : ℕ) : Bool :=
  Test.scan (fun w => (Test.divisors (E.C.toNat*w^2)).all fun r => !(E.survives j w r))
    1 (2*E.B.toNat).sqrt

theorem clean_sound {j : ℕ} (hc : E.cleanTest j = true) : E.Clean := by
  intro R hr m hm he
  let P := R+R
  have hp : E.Outer P := E.outer_double hr
  have hh := E.height_zmul hp m
  rw [show m • P = 0 from he,E.height_zero] at hh
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hz : E.height P = 0 := (mul_eq_zero.mp hh.symm).resolve_left (by positivity)
  by_contra hn
  obtain ⟨s,w,hs,hw,hu,hv,hb,ha⟩ := E.twice_squares hp hn ⟨R,hr,rfl⟩
  have hl := (E.zero_bound hp hz).2
  rw [hv] at hl
  have hB := E.pos
  have hl' : w*w ≤ 2*E.B.toNat := by
    rw [←sq]
    have hl'' : (w:ℤ)^2 ≤ 2*(E.B.toNat:ℤ) := by rw [Int.toNat_of_nonneg hB.le]; exact hl.le
    exact_mod_cast hl''
  have hC := E.small
  have hw' : 0 < E.C.toNat := by omega
  obtain ⟨r,hmem,hroot⟩ := rootOf_mem (by positivity : 0 < E.C.toNat*w^2)
    (s:=s) (by rw [hu,hv] at ha; push_cast; rwa [Int.toNat_of_nonneg hC.le])
  rw [cleanTest,Test.scan_iff] at hc
  have ht := List.all_eq_true.mp (hc w hw (by have := Nat.le_sqrt.mpr hl'; omega)) r hmem
  have hs' : E.survives j w r = true := by
    simp only [survives,hroot,←hu,←hv,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨⟨⟨(E.pack hp).outer,hb⟩,ha⟩,E.stays_of_zero hp hz j⟩
  simp [hs'] at ht

end Rudin.Elliptic.Split
