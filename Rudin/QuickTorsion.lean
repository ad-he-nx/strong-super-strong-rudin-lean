/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.QuickGroup

@[expose] public section


namespace Rudin.Elliptic.Split
variable (E : Split) {P : E.Pt}

theorem small_root {N s : ℕ} (hn : 0 < N) (hs : Pattern.sq ((s:ℤ)^2-N) = true) :
    ∃ r : ℕ, 0 < r ∧ r ∣ N ∧ r*r ≤ N ∧ rootOf N r = s := by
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
  refine ⟨s-z.natAbs,by omega,⟨_,hh⟩,?_,?_⟩
  · rw [hh]
    exact Nat.mul_le_mul_left _ (by omega)
  rw [rootOf,hh,Nat.mul_div_cancel_left _ (by omega)]
  omega

def bounded (j w r : ℕ) : Bool :=
  let v := w*w
  let N := E.C.toNat*v
  let s := rootOf N r
  let u := s*s
  let b := E.B.toNat
  decide (r*r ≤ N) && decide (b*v ≤ u) && decide (u < 2*b^2) &&
    decide (s.gcd w = 1) && Test.square (u-b*v) && Test.square (u-N) &&
    E.stays j u v

def fastClean (j : ℕ) : Bool :=
  (List.range' 1 (2*E.B.toNat).sqrt).all fun w =>
    let N := E.C.toNat*w^2
    (List.range' 1 N.sqrt).all fun r => decide (N%r ≠ 0) || !(E.bounded j w r)

theorem fastClean_sound {j : ℕ} (hc₀ : E.fastClean j = true) : E.Clean := by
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
  obtain ⟨r,hpos,hdiv,hr,hroot⟩ := small_root (by positivity : 0 < E.C.toNat*w^2)
    (s:=s) (by rw [hu,hv] at ha; push_cast; rwa [Int.toNat_of_nonneg hC.le])
  have hu' := (E.zero_bound hp hz).1
  have hle : E.B.toNat*(w*w) ≤ s*s := by
    have hh : E.B*(w:ℤ)^2 ≤ (s:ℤ)^2 := by rw [←hu,←hv]; exact (E.pack hp).outer
    rw [←Int.toNat_of_nonneg hB.le] at hh
    rw [←sq,←sq]
    exact_mod_cast hh
  have hle' : E.C.toNat*(w*w) ≤ s*s :=
    (Nat.mul_le_mul_right _ (Int.toNat_le_toNat E.large.le)).trans hle
  have hbnd : s*s < 2*E.B.toNat^2 := by
    rw [hu,←Int.toNat_of_nonneg hB.le] at hu'
    rw [←sq]
    exact_mod_cast hu'
  have hc : s.gcd w = 1 := by
    have hh := Int.isCoprime_iff_gcd_eq_one.mp (E.pack hp).cop
    rw [hu,hv,Int.gcd_def,Int.natAbs_pow,Int.natAbs_pow,Int.natAbs_natCast,Int.natAbs_natCast] at hh
    exact (Nat.Coprime.of_dvd (dvd_pow_self s (by decide : 2 ≠ 0))
      (dvd_pow_self w (by decide : 2 ≠ 0)) hh).gcd_eq_one
  have hsquare (b : ℤ) (hb₀ : 0 < b) (hlb : b.toNat*(w*w) ≤ s*s)
      (hsq : Pattern.sq ((E.pack hp).u-b*(E.pack hp).v) = true) :
      Test.square (s*s-b.toNat*(w*w)) = true := by
    rw [Test.square_iff,←Int.isSquare_natCast_iff,Nat.cast_sub hlb]
    push_cast
    rw [Int.toNat_of_nonneg hb₀.le,←sq,←sq,←hu,←hv]
    rwa [Pattern.sq_iff,Rat.isSquare_intCast_iff] at hsq
  have hmem : r ∈ List.range' 1 (E.C.toNat*w^2).sqrt :=
    List.mem_range'_1.mpr ⟨hpos,by have := Nat.le_sqrt.mpr hr; omega⟩
  have ht := List.all_eq_true.mp (List.all_eq_true.mp hc₀ w
    (List.mem_range'_1.mpr ⟨hw,by have := Nat.le_sqrt.mpr hl'; omega⟩)) r hmem
  have hs' : E.bounded j w r = true := by
    unfold bounded
    dsimp only
    rw [←sq w,hroot,sq w]
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    rw [sq] at hr
    refine ⟨⟨⟨⟨⟨⟨hr,hle⟩,hbnd⟩,hc⟩,hsquare E.B hB hle hb⟩,hsquare E.C hC hle' ha⟩,?_⟩
    rw [←sq,←sq,Nat.cast_pow,Nat.cast_pow,←hu,←hv]
    exact E.stays_of_zero hp hz j
  simp [hs',Nat.mod_eq_zero_of_dvd hdiv] at ht

end Rudin.Elliptic.Split
