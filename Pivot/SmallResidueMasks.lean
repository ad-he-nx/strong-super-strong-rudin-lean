module

public import Pivot.SmallNormalize
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Data.Nat.BinaryRec
public import Mathlib.Data.Nat.ModEq

@[expose] public section

/-!
# One-sided congruence tests for signed classes

Scale square residues by a possibly nonunit coefficient. The bit for a
residue is set by OR, since several roots can reach the same position.
The balanced tree has depth logarithmic in the number of roots used.
The local predicates and both chart alternatives come from SmallNormalize.
-/

set_option autoImplicit false

namespace RudinEC.SignData

/-- The least nonnegative residue for a positive modulus, including for
negative class coefficients and negative shifts. -/
def residueIndex (m : ℕ) (x : ℤ) : ℕ := (x % (m : ℤ)).toNat

/-- Inclusive bound on the square roots that must be inspected. -/
def squareEnd (m : ℕ) : ℕ := if m = 128 then 31 else if m = 8 then 2 else m / 2

/-- The block starts at b and has capacity 2^k. Suppress an entire right
subtree whenever its first index would exceed the inclusive endpoint. -/
def maskBlock (m c last : ℕ) : ℕ → ℕ → ℕ
  | 0, b => 1 <<< ((c * b^2) % m)
  | k + 1, b =>
    let mid := b + 2^k
    let left := maskBlock m c last k b
    if mid ≤ last then left ||| maskBlock m c last k mid else left

/-- For s = 8, 16, 32 or 64, set precisely the multiples of s below 128. -/
def strideBits (s : ℕ) : ℕ := (2^128 - 1) / (2^s - 1)

/-- One class of squares of stride s before multiplication by c.
For a coefficient twice an odd number the stride doubles. -/
def scaleBand (s c z : ℕ) : ℕ :=
  let t := if c % 2 = 0 then 2*s else s
  strideBits t <<< ((c*z) % t)

def tinyBit (c z : ℕ) : ℕ := 1 <<< ((c*z) % 128)

/-- Five terms for the 128-bit mask. -/
def dyadicMask (c : ℕ) : ℕ :=
  scaleBand 8 c 1 ||| (scaleBand 32 c 4 |||
    (tinyBit c 16 ||| (tinyBit c 64 ||| tinyBit c 0)))

/-- The square residues modulo eight are 0, 1 and 4. -/
def eightMask (c : ℕ) : ℕ := 1 ||| ((1 <<< (c%8)) ||| (1 <<< ((c*4)%8)))

def residueMaskNat (m c : ℕ) : ℕ :=
  if m = 128 ∧ c % 4 ≠ 0 then dyadicMask c
  else if m = 8 then eightMask c
  else
    let last := squareEnd m
    maskBlock m c last (last.log2 + 1) 0

/-- Reduce the signed coefficient just once. -/
def scaledMask (m : ℕ) (c : ℤ) : ℕ := residueMaskNat m (residueIndex m c)

/-- Concatenate two copies before shifting. Only bits below m are used
because the unshifted first mask participates in the intersection. -/
def alignMask (m B : ℕ) (u : ℤ) : ℕ := (B ||| (B <<< m)) >>> residueIndex m u

def affineMasks (m A B C : ℕ) (U V : ℤ) : Bool :=
  decide (((A &&& alignMask m B U) &&& alignMask m C V) ≠ 0)

def maskHas (B i : ℕ) : Bool := decide ((B &&& (1 <<< i)) ≠ 0)

def verticalMasks (m B C : ℕ) (a h U V : ℤ) : Bool :=
  maskHas B (residueIndex m (a + U*h)) && maskHas C (residueIndex m (a + V*h))

def affineTest (d : SignData) (m : ℕ) (U V : ℤ) : Bool :=
  affineMasks m (scaledMask m d.u) (scaledMask m d.v) (scaledMask m d.w) U V

def verticalTest (d : SignData) (m : ℕ) (h U V : ℤ) : Bool :=
  verticalMasks m (scaledMask m d.v) (scaledMask m d.w) d.u h U V

variable {d : SignData} {m : ℕ} {c x h U V : ℤ}

private lemma index_lt (hm : 0 < m) (x : ℤ) : residueIndex m x < m := by
  have pos : (0 : ℤ) < m := by omega
  have hn := Int.emod_nonneg x pos.ne'
  have he := Int.emod_lt_of_pos x pos
  unfold residueIndex
  rw [← Int.ofNat_lt, Int.toNat_of_nonneg hn]
  exact he

private lemma index_congr (hm : 0 < m) (x : ℤ) :
    (residueIndex m x : ℤ) ≡ x [ZMOD (m : ℤ)] := by
  have pos : (0 : ℤ) < m := by omega
  unfold residueIndex
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ pos.ne')]
  exact Int.mod_modEq _ _

private lemma index_of_congr {i : ℕ} (e : x ≡ (i : ℤ) [ZMOD (m : ℤ)]) :
    residueIndex m x = i % m := by
  unfold residueIndex
  rw [e.eq, ← Int.natCast_mod, Int.toNat_natCast]

private lemma index_add (hm : 0 < m) (a u : ℤ) :
    residueIndex m (a + u) = (residueIndex m a + residueIndex m u) % m := by
  apply index_of_congr
  rw [Int.natCast_add]
  exact ((index_congr hm a).add (index_congr hm u)).symm

/-! ## Every square has a short representative -/

private lemma half_root (hm : 0 < m) (r : ℤ) :
    ∃ i : ℕ, i ≤ m / 2 ∧ (i : ℤ)^2 ≡ r^2 [ZMOD (m : ℤ)] := by
  let n := residueIndex m r
  have hn : n < m := index_lt hm r
  have he : (n : ℤ) ≡ r [ZMOD (m : ℤ)] := index_congr hm r
  by_cases hs : n ≤ m / 2
  · exact ⟨n, hs, he.pow 2⟩
  have hz : (m : ℤ) ≡ 0 [ZMOD (m : ℤ)] := (dvd_refl _).modEq_zero_int
  have hneg : ((m - n : ℕ) : ℤ) ≡ -r [ZMOD (m : ℤ)] := by
    rw [Int.natCast_sub hn.le]
    simpa only [zero_sub] using hz.sub he
  exact ⟨m - n, by omega, by simpa only [neg_sq] using hneg.pow 2⟩

/-- In the dyadic branches, reflecting i about m/4 keeps its square.
At 128 the midpoint 32 also has the same square as zero. -/
private lemma short_root (hm : 0 < m) (r : ℤ) :
    ∃ i : ℕ, i ≤ squareEnd m ∧ (i : ℤ)^2 ≡ r^2 [ZMOD (m : ℤ)] := by
  obtain ⟨i, hi, hi'⟩ := half_root hm r
  by_cases h128 : m = 128
  · subst m
    by_cases low : i < 32
    · exact ⟨i, by change i ≤ 31; omega, hi'⟩
    by_cases mid : i = 32
    · subst i
      refine ⟨0, Nat.zero_le _, ?_⟩
      refine Int.ModEq.trans ?_ hi'
      decide
    refine ⟨64 - i, by change 64 - i ≤ 31; omega, ?_⟩
    refine Int.ModEq.trans ?_ hi'
    rw [show ((64 - i : ℕ) : ℤ) = 64 - (i : ℤ) by omega]
    exact Int.modEq_iff_dvd.mpr ⟨(i : ℤ) - 32, by push_cast; ring⟩
  by_cases h8 : m = 8
  · subst m
    by_cases low : i ≤ 2
    · exact ⟨i, low, hi'⟩
    refine ⟨4 - i, by change 4 - i ≤ 2; omega, ?_⟩
    refine Int.ModEq.trans ?_ hi'
    rw [show ((4 - i : ℕ) : ℤ) = 4 - (i : ℤ) by omega]
    exact Int.modEq_iff_dvd.mpr ⟨(i : ℤ) - 2, by push_cast; ring⟩
  exact ⟨i, by simpa [squareEnd, h128, h8] using hi, hi'⟩

/-! ## Membership in a scaled mask -/

private lemma bit_singleton (i : ℕ) : ((1 : ℕ) <<< i).testBit i = true := by
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_self]

private lemma bit_nonzero {A i : ℕ} (hit : A.testBit i = true) : A ≠ 0 := by
  intro he
  subst A
  exact Bool.false_ne_true ((Nat.zero_testBit i).symm.trans hit)

private lemma shift_true {B i : ℕ} (s : ℕ) (hit : B.testBit i = true) :
    (B <<< s).testBit (i+s) = true := by
  have ge : s ≤ i+s := by omega
  have ng : ¬ i+s < s := by omega
  simp [Nat.testBit_shiftLeft, ge, ng, hit]

private lemma maskBlock_hit (m c last i k b : ℕ) (hi : i ≤ last)
    (lo : b ≤ i) (top : i < b + 2^k) :
    (maskBlock m c last k b).testBit ((c * i^2) % m) = true := by
  induction k generalizing b with
  | zero =>
    rw [pow_zero] at top
    have he : b = i := by omega
    subst b
    rw [maskBlock]
    exact bit_singleton _
  | succ k ih =>
    rw [pow_succ] at top
    simp only [maskBlock]
    by_cases active : b + 2^k ≤ last
    · rw [if_pos active, Nat.testBit_lor]
      by_cases lower : i < b + 2^k
      · simp [ih b lo lower]
      · have h := ih (b + 2^k) (by omega) (by omega)
        simp [h]
    · rw [if_neg active]
      exact ih b lo (by omega)

/-! ## Constant-size masks modulo 128 -/

private def BandOK (s : ℕ) : Prop :=
  0 < s ∧ s ∣ 128 ∧ ∀ j : Fin (128/s), (strideBits s).testBit (j.val*s) = true

private lemma band_support {s n y : ℕ} (ok : BandOK s) (h : n ≡ y [MOD s]) :
    ((strideBits s) <<< (y%s)).testBit (n%128) = true := by
  let a := n%128
  have e : a%s = y%s := ((Nat.mod_modEq n 128).of_dvd ok.2.1).trans h
  have hi : a/s < 128/s := by
    apply (Nat.div_lt_iff_lt_mul ok.1).mpr
    rw [Nat.div_mul_cancel ok.2.1]
    exact Nat.mod_lt n (by decide : 0 < (128 : ℕ))
  have hb : (strideBits s).testBit ((a/s)*s) = true := ok.2.2 ⟨a/s,hi⟩
  have eq : (a/s)*s + y%s = a := by
    rw [← e, Nat.mul_comm, Nat.add_comm]
    exact Nat.mod_add_div a s
  have share := shift_true (y%s) hb
  rw [eq] at share
  exact share

private lemma scaleBand_hit {i z s : ℕ} (c : ℕ) (h : i^2 ≡ z [MOD s])
    (p : BandOK s) (p2 : BandOK (2*s)) :
    (scaleBand s c z).testBit ((c*i^2)%128) = true := by
  by_cases hc : c%2 = 0
  · simp only [scaleBand, if_pos hc]
    apply band_support p2
    obtain ⟨b, he⟩ := (Nat.dvd_iff_mod_eq_zero.mpr hc : 2 ∣ c)
    rw [he, Nat.mul_assoc, Nat.mul_assoc]
    exact (h.mul_left b).mul_left' 2
  · simp only [scaleBand, if_neg hc]
    exact band_support p (h.mul_left c)

private lemma tiny_hit {i z : ℕ} (c : ℕ) (h : i^2 ≡ z [MOD 128]) :
    (tinyBit c z).testBit ((c*i^2)%128) = true := by
  have e : (c*i^2)%128 = (c*z)%128 := h.mul_left c
  rw [e]
  exact bit_singleton _

private lemma dyadic_classes : ∀ j : Fin 32,
    j.val^2 ≡ 1 [MOD 8] ∨ j.val^2 ≡ 4 [MOD 32] ∨
    j.val^2 ≡ 16 [MOD 128] ∨ j.val^2 ≡ 64 [MOD 128] ∨ j.val^2 ≡ 0 [MOD 128] := by
  decide

private lemma dyadic_hit (c i : ℕ) (hi : i ≤ 31) :
    (dyadicMask c).testBit ((c*i^2)%128) = true := by
  simp only [dyadicMask, Nat.testBit_lor]
  rcases dyadic_classes ⟨i, by omega⟩ with h | h | h | h | h
  · rw [scaleBand_hit c h (by unfold BandOK; decide) (by unfold BandOK; decide)] <;> simp
  · rw [scaleBand_hit c h (by unfold BandOK; decide) (by unfold BandOK; decide)] <;> simp
  · rw [tiny_hit c h] <;> simp
  · rw [tiny_hit c h] <;> simp
  · rw [tiny_hit c h] <;> simp

private lemma eight_hit (c i : ℕ) (hi : i ≤ 2) :
    (eightMask c).testBit ((c*i^2)%8) = true := by
  simp only [eightMask, Nat.testBit_lor]
  have h : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases h with h | h | h <;> subst i
  · rw [show (c*0^2)%8 = 0 by simp, show (1 : ℕ).testBit 0 = true by decide] <;> simp
  · rw [show (c*1^2)%8 = c%8 by simp, bit_singleton (c%8)] <;> simp
  · rw [show (2 : ℕ)^2 = 4 by decide, bit_singleton ((c*4)%8)] <;> simp

private lemma residueMaskNat_hit (m c i : ℕ) (hi : i ≤ squareEnd m) :
    (residueMaskNat m c).testBit ((c*i^2)%m) = true := by
  unfold residueMaskNat
  by_cases h : m = 128 ∧ c % 4 ≠ 0
  · rw [if_pos h]
    obtain ⟨h₁, _⟩ := h
    subst m
    exact dyadic_hit c i hi
  rw [if_neg h]
  by_cases h₈ : m = 8
  · rw [if_pos h₈]
    subst m
    exact eight_hit c i hi
  rw [if_neg h₈]
  have bound : squareEnd m < 2 ^ ((squareEnd m).log2 + 1) := Nat.lt_log2_self
  exact maskBlock_hit m c (squareEnd m) i ((squareEnd m).log2 + 1)
    0 hi (Nat.zero_le _) (by rw [zero_add]; exact lt_of_le_of_lt hi bound)

/-- The coefficient and square root may both be nonunits. -/
lemma scaled_sound (hm : 0 < m) (hyp : matchSq (m : ℤ) c x) :
    (scaledMask m c).testBit (residueIndex m x) = true := by
  obtain ⟨r, hr⟩ := hyp
  obtain ⟨i, hi, he⟩ := short_root hm r
  have eq : residueIndex m x = (residueIndex m c * i^2) % m := by
    apply index_of_congr
    rw [Int.natCast_mul, Nat.cast_pow]
    exact hr.trans ((index_congr hm c).mul he).symm
  rw [eq]
  exact residueMaskNat_hit m (residueIndex m c) i hi

/-! ## Shift and intersection -/

private lemma doubled_support {B i m : ℕ} (hi : i < m + m)
    (hit : B.testBit (i % m) = true) :
    (B ||| (B <<< m)).testBit i = true := by
  rw [Nat.testBit_lor]
  by_cases low : i < m
  · rw [Nat.mod_eq_of_lt low] at hit
    simp [hit]
  let j := i - m
  have hj : j < m := by omega
  have eq : i = j + m := by omega
  have hb : B.testBit j = true := by
    rwa [eq, Nat.add_mod_right, Nat.mod_eq_of_lt hj] at hit
  have high : (B <<< m).testBit i = true := by
    rw [eq]
    exact shift_true m hb
  simp [high]

private lemma align_sound {a u : ℤ} {B : ℕ} (hm : 0 < m)
    (hit : B.testBit (residueIndex m (a + u)) = true) :
    (alignMask m B u).testBit (residueIndex m a) = true := by
  rw [index_add hm] at hit
  have la := index_lt hm a
  have lu := index_lt hm u
  have sum : residueIndex m a + residueIndex m u < m+m := by omega
  have large := doubled_support sum hit
  rw [alignMask, Nat.testBit_shiftRight]
  simpa only [Nat.add_comm] using large

private lemma maskHas_sound {B i : ℕ} (hit : B.testBit i = true) : maskHas B i = true := by
  unfold maskHas
  apply decide_eq_true
  apply bit_nonzero (i := i)
  rw [Nat.testBit_land, hit, bit_singleton]
  rfl

private lemma affineMasks_hit {A B C : ℕ} {a : ℤ} (hm : 0 < m)
    (ha : A.testBit (residueIndex m a) = true)
    (hb : B.testBit (residueIndex m (a+U)) = true)
    (hc : C.testBit (residueIndex m (a+V)) = true) :
    affineMasks m A B C U V = true := by
  have b := align_sound hm hb
  have c := align_sound hm hc
  unfold affineMasks
  apply decide_eq_true
  apply bit_nonzero (i := residueIndex m a)
  rw [Nat.testBit_land, Nat.testBit_land, ha, b, c]
  rfl

theorem affine_sound (hm : 0 < m) (hyp : d.affine (m : ℤ) U V) :
    affineTest d m U V = true := by
  obtain ⟨a, hu, hv, hw⟩ := hyp
  exact affineMasks_hit hm (scaled_sound hm hu) (scaled_sound hm hv) (scaled_sound hm hw)

theorem vertical_sound (hm : 0 < m) (hyp : d.vertical (m : ℤ) h U V) :
    verticalTest d m h U V = true := by
  unfold verticalTest verticalMasks
  rw [maskHas_sound (scaled_sound hm hyp.1), maskHas_sound (scaled_sound hm hyp.2)]
  rfl

/-! ## Reusing lower-period masks at prime squares -/

/-- Place 2^k copies of a block of width s by repeated doubling. -/
def repeatMask (s B : ℕ) : ℕ → ℕ
  | 0 => B
  | k+1 =>
    let L := repeatMask s B k
    L ||| (L <<< (2^k*s))

private lemma repeat_hit {B i : ℕ} (s k j : ℕ) (hj : j < 2^k)
    (hit : B.testBit i = true) : (repeatMask s B k).testBit (i+j*s) = true := by
  induction k generalizing j with
  | zero =>
    rw [pow_zero] at hj
    have eq : j = 0 := by omega
    simpa only [repeatMask, eq, zero_mul, add_zero] using hit
  | succ k ih =>
    rw [pow_succ] at hj
    simp only [repeatMask, Nat.testBit_lor]
    by_cases low : j < 2^k
    · simp [ih j low]
    · have nj : j - 2^k < 2^k := by omega
      have le : 2^k ≤ j := by omega
      have eq : i+j*s = (i+(j-2^k)*s)+2^k*s := by
        rw [Nat.add_assoc, ← Nat.add_mul, Nat.sub_add_cancel le]
      rw [eq, shift_true (2^k*s) (ih (j-2^k) nj)] <;> simp

private lemma period_hit {p n B : ℕ} (hp : 0 < p) (low : n < p^2)
    (hit : B.testBit (n%p) = true) :
    (repeatMask p B (p.log2+1) % (2^(p^2))).testBit n = true := by
  have small : n/p < p := (Nat.div_lt_iff_lt_mul hp).mpr (by simpa [pow_two] using low)
  have hj : n/p < 2^(p.log2+1) := small.trans Nat.lt_log2_self
  have h := repeat_hit p (p.log2+1) (n/p) hj hit
  have eq : n%p + n/p*p = n := by rw [Nat.mul_comm, Nat.mod_add_div]
  rw [eq] at h
  have high : ¬ p^2 ≤ n := not_le_of_gt low
  simp [Nat.testBit_mod_two_pow, low, high, h]

/-- When p divides c, multiplying by c lifts the congruence to p².
Otherwise copy the nonzero root classes periodically and set bit zero
separately. Each branch inspects at most floor(p/2)+1 roots. -/
def primeMaskNat (p c : ℕ) : ℕ :=
  let last := p/2
  let k := last.log2+1
  if c%p = 0 then maskBlock (p^2) c last k 0
  else
    let B := maskBlock p c last k 1
    1 ||| (repeatMask p B (p.log2+1) % (2^(p^2)))

/-- At two retain the exact generic scan modulo four. -/
def primeMask (p : ℕ) (c : ℤ) : ℕ :=
  if p = 2 then scaledMask (p^2) c else primeMaskNat p (residueIndex (p^2) c)

private lemma nat_half_root {p : ℕ} (hp : 0 < p) (r : ℕ) :
    ∃ i : ℕ, i ≤ p/2 ∧ i^2 ≡ r^2 [MOD p] := by
  obtain ⟨i, hi, he⟩ := half_root hp (r : ℤ)
  refine ⟨i, hi, Int.natCast_modEq_iff.mp ?_⟩
  simpa only [Nat.cast_pow] using he

private lemma primeMaskNat_hit {p : ℕ} (pr : p.Prime) (c r : ℕ) :
    (primeMaskNat p c).testBit ((c*r^2) % (p^2)) = true := by
  obtain ⟨i,hi,he⟩ := nat_half_root pr.pos r
  have top : i < 2^((p/2).log2+1) := lt_of_le_of_lt hi Nat.lt_log2_self
  by_cases hc : c%p = 0
  · simp only [primeMaskNat, if_pos hc]
    have e : (c*r^2)%(p^2) = (c*i^2)%(p^2) := by
      obtain ⟨b, hb⟩ := (Nat.dvd_iff_mod_eq_zero.mpr hc : p ∣ c)
      rw [hb, pow_two p, Nat.mul_assoc, Nat.mul_assoc]
      exact (he.symm.mul_left b).mul_left' p
    rw [e]
    exact maskBlock_hit (p^2) c (p/2) i ((p/2).log2+1) 0 hi (Nat.zero_le _) (by omega)
  · simp only [primeMaskNat, if_neg hc, Nat.testBit_lor]
    by_cases hz : i = 0
    · subst i
      have h0 : r^2 ≡ 0 [MOD p] := by simpa using he.symm
      have div : p ∣ r := pr.dvd_of_dvd_pow (Nat.modEq_zero_iff_dvd.mp h0)
      have zero : (c*r^2)%(p^2) = 0 := Nat.dvd_iff_mod_eq_zero.mp
        (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd div 2) _)
      rw [zero, show (1 : ℕ).testBit 0 = true by decide] <;> simp
    · have low : ((c*r^2)%(p^2))%p = (c*i^2)%p :=
        ((Nat.mod_modEq (c*r^2) (p^2)).of_dvd
          (dvd_pow (dvd_refl p) (by decide : 2 ≠ 0))).trans (he.symm.mul_left c)
      have base : (maskBlock p c (p/2) ((p/2).log2+1) 1).testBit
          (((c*r^2)%(p^2))%p) = true := by
        rw [low]
        exact maskBlock_hit p c (p/2) i ((p/2).log2+1) 1 hi (by omega) (by omega)
      have high := period_hit pr.pos (Nat.mod_lt _ (pow_pos pr.pos 2)) base
      rw [high] <;> simp

lemma prime_scaled_sound {p : ℕ} (pr : p.Prime)
    (hyp : matchSq ((p^2 : ℕ) : ℤ) c x) :
    (primeMask p c).testBit (residueIndex (p^2) x) = true := by
  have hm : 0 < p^2 := pow_pos pr.pos 2
  unfold primeMask
  split
  · exact scaled_sound hm hyp
  obtain ⟨r, hr⟩ := hyp
  have eq : residueIndex (p^2) x =
      (residueIndex (p^2) c * (residueIndex (p^2) r)^2) % (p^2) := by
    apply index_of_congr
    rw [Int.natCast_mul, Nat.cast_pow]
    exact hr.trans ((index_congr hm c).mul ((index_congr hm r).pow 2)).symm
  rw [eq]
  exact primeMaskNat_hit pr _ _

def affinePrimeTest (d : SignData) (p : ℕ) (U V : ℤ) : Bool :=
  affineMasks (p^2) (primeMask p d.u) (primeMask p d.v) (primeMask p d.w) U V

def verticalPrimeTest (d : SignData) (p : ℕ) (h U V : ℤ) : Bool :=
  verticalMasks (p^2) (primeMask p d.v) (primeMask p d.w) d.u h U V

theorem affinePrime_sound {p : ℕ} (pr : p.Prime) (hyp : d.affine ((p:ℤ)^2) U V) :
    affinePrimeTest d p U V = true := by
  have ha : d.affine ((p^2 : ℕ) : ℤ) U V := by simpa only [Nat.cast_pow] using hyp
  obtain ⟨a, hu, hv, hw⟩ := ha
  exact affineMasks_hit (pow_pos pr.pos 2) (prime_scaled_sound pr hu)
    (prime_scaled_sound pr hv) (prime_scaled_sound pr hw)

theorem verticalPrime_sound {p : ℕ} (pr : p.Prime) (hyp : d.vertical ((p:ℤ)^2) h U V) :
    verticalPrimeTest d p h U V = true := by
  have hv : d.vertical ((p^2 : ℕ) : ℤ) h U V := by simpa only [Nat.cast_pow] using hyp
  unfold verticalPrimeTest verticalMasks
  rw [maskHas_sound (prime_scaled_sound pr hv.1), maskHas_sound (prime_scaled_sound pr hv.2)]
  rfl

/-! ## Combinations matching the normalized chart alternatives -/

/-- The p² test shares the second and third coefficient masks between
the two charts. The first mask is needed only in the affine chart. -/
def residuePrime (d : SignData) (p : ℕ) (U V : ℤ) : Bool :=
  let n := p^2
  let B := primeMask p d.v
  let C := primeMask p d.w
  (decide (¬ (p : ℤ) ∣ d.u) && verticalMasks n B C d.u 0 U V) ||
    affineMasks n (primeMask p d.u) B C U V

/-- The two possible vertical offsets use the same two masks modulo eight. -/
def residueTwo (d : SignData) (U V : ℤ) : Bool :=
  let B := scaledMask 8 d.v
  let C := scaledMask 8 d.w
  (decide (¬ (2 : ℤ) ∣ d.u) &&
    (verticalMasks 8 B C d.u 0 U V || verticalMasks 8 B C d.u 4 U V)) ||
      affineTest d 128 U V

theorem residuePrime_sound {p : ℕ} (pr : p.Prime) (loc : d.locally U V) :
    residuePrime d p U V = true := by
  change ((decide (¬ (p : ℤ) ∣ d.u) && verticalPrimeTest d p 0 U V) ||
    affinePrimeTest d p U V) = true
  rcases prime_chart pr loc with ha | ⟨hn, hv⟩
  · simp [affinePrime_sound pr ha]
  · simp [hn, verticalPrime_sound pr hv]

theorem residueTwo_sound (loc : d.locally U V) : residueTwo d U V = true := by
  change ((decide (¬ (2 : ℤ) ∣ d.u) &&
    (verticalTest d 8 0 U V || verticalTest d 8 4 U V)) || affineTest d 128 U V) = true
  have h8 : 0 < (8 : ℕ) := by decide
  have h128 : 0 < (128 : ℕ) := by decide
  rcases dyadic_chart loc with ha | ⟨hn, hv | hv⟩
  · simp [affine_sound h128 ha]
  · simp [hn, vertical_sound h8 hv]
  · simp [hn, vertical_sound h8 hv]


end RudinEC.SignData
