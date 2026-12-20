module

public import Pivot.SmallDifferential
public import Mathlib.Data.Int.ModEq

@[expose] public section

/-!
A division-free test for a fifth point. Representations need be
nonzero only over ℚ. Every step works in the presence of zero divisors
and a common factor modulo the chosen modulus.
-/

set_option autoImplicit false
namespace RudinEC
abbrev Pair := ℤ × ℤ

def dbl (p U V : ℤ) (a : Pair) : Pair :=
  (xNum U V a.1 a.2 a.1 a.2 % p, denom U V a.1 a.2 % p)

def diff (p U V B : ℤ) (a b : Pair) : Pair :=
  (xNum U V a.1 a.2 b.1 b.2 % p, (B * xDen a.1 a.2 b.1 b.2) % p)

def step (p U V B : ℤ) (t : Pair × Pair) (bit : Bool) : Pair × Pair :=
  let w := diff p U V B t.1 t.2
  if bit then (w,dbl p U V t.2) else (dbl p U V t.1,w)

def chain (p U V B : ℤ) (bits : List Bool) : Pair :=
  let e := (B % p, (1:ℤ))
  (bits.foldl (step p U V B) (e,dbl p U V e)).1

def number (i : ℕ) (bits : List Bool) : ℕ :=
  bits.foldl (fun n bit => if bit then 2*n+1 else 2*n) i

variable {U V B p : ℤ} {P Q T : (E U V).Point}

def ModRep (p : ℤ) (P : (E U V).Point) (u : Pair) : Prop :=
  ∃ a b : ℤ, Rep P a b ∧ u.1 ≡ a [ZMOD p] ∧ u.2 ≡ b [ZMOD p]

lemma xNum_mod {x y a b c d e f : ℤ}
    (ha : a ≡ c [ZMOD p]) (hb : b ≡ d [ZMOD p])
    (he : e ≡ x [ZMOD p]) (hf : f ≡ y [ZMOD p]) :
    xNum U V a b e f % p ≡ xNum U V c d x y [ZMOD p] :=
  (Int.mod_modEq ..).trans (((ha.mul he).sub ((hb.mul_left (U*V)).mul hf)).pow 2)

lemma double_mod {u : Pair} (h : ModRep p P u) : ModRep p (P+P) (dbl p U V u) := by
  obtain ⟨a,b,r,ha,hb⟩ := h
  refine ⟨_,_,duplicate r,xNum_mod ha hb ha hb,?_⟩
  exact (Int.mod_modEq ..).trans ((((ha.mul_left 4).mul hb).mul (ha.add (hb.mul_left U))).mul
    (ha.add (hb.mul_left V)))

lemma adjacent_mod {u v : Pair} (h : ModRep p P u) (k : ModRep p Q v) (nz : B ≠ 0)
    (hx : (P-Q).xRep = ![(B:ℚ),1]) : ModRep p (P+Q) (diff p U V B u v) := by
  obtain ⟨a,b,r,ha,hb⟩ := h
  obtain ⟨c,d,s,hc,hd⟩ := k
  refine ⟨_,_,adjacent r s nz hx,xNum_mod ha hb hc hd,?_⟩
  exact (Int.mod_modEq ..).trans ((((ha.mul hd).sub (hb.mul hc)).pow 2).mul_left B)

theorem chain_mod (p : ℤ) (nz : B ≠ 0) (hx : T.xRep = ![(B:ℚ),1]) (bits : List Bool) :
    ModRep p (number 1 bits • T) (chain p U V B bits) := by
  have go (s : List Bool) (i : ℕ) (u v : Pair) (a : ModRep p (i • T) u)
      (b : ModRep p ((i+1) • T) v) :
      ModRep p (number i s • T) ((s.foldl (step p U V B) (u,v)).1) := by
    induction s generalizing i u v with
    | nil => exact a
    | cons bit s ih =>
      have e : (i • T - (i+1) • T).xRep = ![(B:ℚ),1] := by
        rw [succ_nsmul,sub_add_eq_sub_sub,sub_self,zero_sub,
          WeierstrassCurve.Affine.Point.xRep_neg,hx]
      have t := adjacent_mod a b nz e
      have r := double_mod a
      have z := double_mod b
      rw [← add_smul,show i+(i+1) = 2*i+1 by omega] at t
      rw [← add_smul,show i+i = 2*i by omega] at r
      rw [← add_smul,show i+1+(i+1) = 2*i+1+1 by omega] at z
      cases bit
      · exact ih _ _ _ r t
      exact ih _ _ _ t z
  let f : Pair := (B % p,1)
  have h : ModRep p T f :=
    ⟨B,1,⟨1,one_ne_zero,by simp [hx],by simp [hx]⟩,Int.mod_modEq ..,Int.ModEq.rfl⟩
  apply go bits 1 f (dbl p U V f)
  · simpa using h
  simpa only [show (1:ℕ)+1 = 2 by decide,two_smul] using double_mod h

def extra (B H w : ℤ) (u : Pair) : ℤ :=
  (H*u.2)*(H*u.2 + w*(u.1-B*u.2))

theorem extra_square {A B H w q : ℤ} {a b : ℤ}
    (ha : A ≠ 0) (root : IsSquare A) (hit : IsSquare (A+w*q))
    (eq : A*a=b*(A*B+H*q)) :
    IsSquare (extra B H w (a,b)) := by
  have m : extra B H w (a,b) * A = ((H*b)*(H*b))*(A+w*q) := by
    simp only [extra]
    linear_combination H*b*w*eq
  rw [← Rat.isSquare_intCast_iff]
  have e : (extra B H w (a,b):ℚ) = (↑((H*b)*(H*b)*(A+w*q)) : ℚ)/A := by
    apply (eq_div_iff (by exact_mod_cast ha : (A:ℚ) ≠ 0)).mpr
    exact_mod_cast m
  rw [e]
  exact (Rat.isSquare_intCast_iff.mpr ((IsSquare.mul_self _).mul hit)).div
    (Rat.isSquare_intCast_iff.mpr root)

def hasRoot (p n : ℤ) : Bool :=
  (List.range p.toNat).any fun i => decide ((i:ℤ)*i%p = n%p)

theorem hasRoot_of_mod {n y : ℤ} (pos : 0 < p)
    (h : n ≡ y*y [ZMOD p]) : hasRoot p n = true := by
  let i := (y % p).toNat
  have a : (i:ℤ) = y%p := Int.toNat_of_nonneg (Int.emod_nonneg _ pos.ne')
  have b : (i:ℤ) < p := by rw [a]; exact Int.emod_lt_of_pos y pos
  unfold hasRoot
  refine List.any_eq_true.mpr ⟨i,List.mem_range.mpr (by omega),?_⟩
  rw [decide_eq_true_eq,a]
  exact (((Int.mod_modEq y p).mul (Int.mod_modEq y p)).trans h.symm).eq

theorem fifth_mod {A H w q : ℤ} (pos : 0 < p) (nz : B ≠ 0)
    (hx : T.xRep = ![(B:ℚ),1]) (bits : List Bool)
    (ha : A ≠ 0) (root : IsSquare A) (hit : IsSquare (A+w*q))
    (eq : (A:ℚ)*(number 1 bits • T).xRep 0 =
      (number 1 bits • T).xRep 1*((A:ℚ)*B+H*q)) :
    hasRoot p (extra B H w (chain p U V B bits)) = true := by
  obtain ⟨a,b,⟨t,_,e,f⟩,aa,bb⟩ := chain_mod p nz hx bits
  have ratio : A*a=b*(A*B+H*q) := by
    apply Int.cast_injective (α:=ℚ)
    push_cast
    rw [e,f]
    linear_combination t*eq
  have ba := bb.mul_left H
  have congr := ba.mul (ba.add ((aa.sub (bb.mul_left B)).mul_left w))
  obtain ⟨y,hy⟩ := extra_square ha root hit ratio
  apply hasRoot_of_mod (y:=y) pos
  rw [← hy]
  exact congr

end RudinEC
