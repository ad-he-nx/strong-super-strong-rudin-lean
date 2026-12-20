/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.SpanWheels
public import Rudin.SpanLedger

@[expose] public section


/-!
Test all positions at once. The proof follows the individual-offset
argument in SpanQuartet, with a circular bit set for each modulus.
-/
namespace Rudin.Span.Wheel
open Elliptic Finset

theorem thin_card {k m : ℕ} (ht : Stencil.thin k m = true)
    (Y : Finset ℕ) (hh : ∀ i ∈ Y, m.testBit i = true) : Y.card ≤ k := by
  induction k generalizing m Y with
  | zero =>
    rw [Stencil.thin,beq_iff_eq] at ht
    have e : Y = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      simpa [ht] using hh i hi
    simp [e]
  | succ k ih =>
    rw [Stencil.thin] at ht
    have le (i : ℕ) (hi : i ∈ Y) : i ≤ m.log2 := by
      by_contra! h
      have hl := Nat.testBit_lt_two_pow (x:=m) (i:=i)
        (lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by decide) h))
      exact Bool.false_ne_true (hl.symm.trans (hh _ hi))
    have step : (Y.erase m.log2).card ≤ k := by
      apply ih ht
      intro i hi
      obtain ⟨hne,hy⟩ := Finset.mem_erase.mp hi
      rw [Nat.testBit_mod_two_pow,decide_eq_true (lt_of_le_of_ne (le _ hy) hne),hh _ hy,Bool.true_and]
    have : Y.card-1 ≤ (Y.erase m.log2).card := Finset.pred_card_le_card_erase
    omega

def bitmap (A B : ℤ) (H : ℕ) :=
  keep (B*(B+H*A)) (-B*A) standard % 2^(2*H+1)

theorem one_hit {A B : ℤ} {H t : ℕ} (size : H ≤ 1800) (lt : t < 2*H+1)
    (hit : IsSquare (B*(B+((H:ℤ)-t)*A))) : (bitmap A B H).testBit t = true := by
  rw [bitmap,Nat.testBit_mod_two_pow,decide_eq_true lt,Bool.true_and]
  apply keep_hit _ (by omega)
  rwa [show B*(B+H*A)+ -B*A*t = B*(B+((H:ℤ)-t)*A) by ring]

def trials (r : Parameters) (p : Pattern) (d : ℤ) (M : ℕ) :=
  (List.range' 3 ((M-1)/2) 2).all fun k =>
    let x := p.ratioPair d k
    if r.B*Int.gcd x.1 x.2 ≤ x.1.natAbs then
      Stencil.thin (r.J-1) (bitmap x.1 x.2 r.W)
    else true

def arithmetic (r : Parameters) (p : Pattern) (d : ℤ) (j L M : ℕ) (mods : List ℕ) :=
  decide (0 < d) && p.groupTest mods j && decide (p.c ≤ 2048 ∧ r.W ≤ 1800 ∧ 0 < r.J) && p.oddTest &&
    p.parentFree && heightTest p r.H L M && trials r p d M

variable {n : ℕ} {a q : ℤ} {v : ℕ → ℕ} {p : Pattern} {i j L M : ℕ}
    {d e : ℤ} {P : Parameters}

theorem trial_exclusion (o : Occurs n v p i e) (r : Rival n q a v)
    (hc : ValueBound n q a v P.H) (floor : P.B ≤ q.natAbs)
    {l m : ℕ} (hm : m ≤ n) (hl : l ≤ i) (hi : i ≤ m)
    (wide : v m - v l ≤ P.W) (many : P.J ≤ m+1-l)
    (hd : e = d ∨ e = -d) (hr : GroupTests p) (hs : p.c ≤ 2048)
    (hlim : P.W ≤ 1800) (hpos : 0 < P.J) (ho : p.oddTest = true) (hf : p.parentFree = true)
    (ht : heightTest p P.H L M = true) (hx : trials P p d M = true) : False := by
  obtain ⟨k,hk,hk',heq⟩ := o.multiple_P r hr hs ho hf
  have hc' := height_limit o r hc hs heq ht
  have hg : Ladder.Shows (p.base,1) p.P :=
    ⟨p.outer_P,by rw [p.pack_P]; exact ⟨1,by simp [Pattern.z₀],by simp [Pattern.z₀]⟩⟩
  have ht' := (hg.ladder k).1.sign heq
  have step : P.B * Int.gcd (p.ratioPair d k).1 (p.ratioPair d k).2 ≤
      (p.ratioPair d k).1.natAbs := by
    have hh := (Nat.mul_le_mul_right _ floor).trans_eq (slope o r heq)
    rcases hd with hh'|hh'
    · rwa [←hh']
    · rw [hh'] at hh
      simpa only [Pattern.ratioPair,mul_neg,neg_mul,Int.gcd_neg] using hh
  obtain ⟨x,hx'⟩ := hk
  have test := List.all_eq_true.mp hx k (List.mem_range'.mpr ⟨x-1,by omega,by omega⟩)
  dsimp only at test
  rw [ite_eq_left step] at test
  let f := fun t => if e=d then P.W+v i-v t else P.W+v t-v i
  have hv := r.le hl (hi.trans hm)
  have hw := r.le hi hm
  let Y := (Icc l m).image f
  have lim : Y.card ≤ P.J-1 := by
    apply thin_card test
    intro z hz
    obtain ⟨t,h,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp h
    have h₃ := r.le h₁ (h₂.trans hm)
    have h₄ := r.le h₂ hm
    apply one_hit hlim
    · unfold f; split <;> omega
    · have hh := o.filter_square r ht' (h₂.trans hm)
      change IsSquare (p.filterValue d ((P.W:ℤ)-f t)
        (Ladder.pair p.E.B p.E.C (p.base,1) k).1)
      by_cases h : e=d
      · rw [←h,show (P.W:ℤ)-f t = (v t:ℤ)-v i by simp only [f,h,↓reduceIte]; omega]
        exact hh
      · rw [hd.resolve_left h] at hh
        rw [show (P.W:ℤ)-f t = -((v t:ℤ)-v i) by simp only [f,h,↓reduceIte]; omega]
        convert hh using 1
        unfold Pattern.filterValue
        ring
  have hcard : (Icc l m).card ≤ Y.card := by
    refine Finset.card_le_card_of_injOn f (fun t h => Finset.mem_image_of_mem _ h) ?_
    · intro t ht u hu eq
      obtain ⟨h₁,h₂⟩ := mem_Icc.mp ht
      obtain ⟨h₃,h₄⟩ := mem_Icc.mp hu
      have := r.le h₁ (h₂.trans hm)
      have := r.le h₂ hm
      have := r.le h₃ (h₄.trans hm)
      have := r.le h₄ hm
      rcases lt_trichotomy t u with h|h|h
      · have := r.rise t u h (h₄.trans hm)
        unfold f at eq; split at eq <;> omega
      · exact h
      · have := r.rise u t h (h₂.trans hm)
        unfold f at eq; split at eq <;> omega
  
  rw [Nat.card_Icc] at hcard
  omega

def check (e : Entry) (P : Parameters) (x y : ℕ) :=
  @decide (Aligned e.p e.d x y e.z ∨ Aligned e.p (-e.d) x y e.z)
    (by unfold Aligned; infer_instance) &&
  arithmetic P e.p e.d e.j e.L e.M e.mods

def mask (P : Parameters) (x y : ℕ) : List Entry → ℕ
  | [] => 0
  | e :: es => (if check e P x y then 2^e.z else 0) ||| mask P x y es

theorem marked {P : Parameters} {x y z : ℕ} {es : List Entry}
    (h : (mask P x y es).testBit z = true) :
    ∃ e : Entry, e.z = z ∧ check e P x y = true := by
  induction es with
  | nil => simp [mask] at h
  | cons e es ih =>
    rw [mask,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h|h
    · split at h
      next ok =>
        rw [Nat.testBit_two_pow,decide_eq_true_eq] at h
        exact ⟨e,by omega,ok⟩
      next => simp at h
    · exact ih h

def compile (P : Parameters) (book : Book) : Masks := fun x y => mask P x y (book x y)

theorem sound (P : Parameters) (book : Book) : ValidMasks P (compile P book) := by
  intro n q a v r hc floor l m hm wide many i j k t li ij jk kt tm
  apply Bool.eq_false_iff.mpr
  intro hx
  obtain ⟨u,hz,ok⟩ := marked hx
  simp only [check,arithmetic,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨fits,⟨⟨⟨⟨⟨⟨hd,hg⟩,hs⟩,ho⟩,hf⟩,hh⟩,test⟩⟩ := ok
  rw [hz] at fits
  have v₁ := r.rise i j ij (by omega)
  have v₂ := r.rise j k jk (by omega)
  have v₃ := r.rise k t kt (by omega)
  have cross (d : ℤ) (he : d = u.d ∨ d = -u.d)
      (align : Aligned u.p d (v j-v i) (v k-v i) (v t-v i)) : False := by
    have dn : d ≠ 0 := by omega
    rcases align with ⟨h₁,h₂,h₃⟩ | ⟨h₁,h₂,h₃⟩
    · have o : Occurs n v u.p i d :=
        ⟨by omega,dn,⟨j,by omega,by omega⟩,⟨k,by omega,by omega⟩,⟨t,by omega,by omega⟩⟩
      exact trial_exclusion o r hc floor hm li (by omega) wide many he
        (u.p.group_sound hg) hs.1 hs.2.1 hs.2.2 ho hf hh test
    · have o : Occurs n v u.p t d :=
        ⟨by omega,dn,⟨k,by omega,by omega⟩,⟨j,by omega,by omega⟩,⟨i,by omega,by omega⟩⟩
      exact trial_exclusion o r hc floor hm (by omega) tm wide many he
        (u.p.group_sound hg) hs.1 hs.2.1 hs.2.2 ho hf hh test
  exact fits.elim (cross _ (Or.inl rfl)) (cross _ (Or.inr rfl))

def replay (data : Certificates) (j : ℕ) : Bool :=
  Search.early j (compile earlyRange (lookup data.small)) &&
  Search.middle (compile middleRange (lookup data.wide))

theorem verified (data : Certificates) {j : ℕ} (hj : 12 ≤ j)
    (init : Initial j) (ok : replay data j = true) : SpanLaw := by
  rw [replay,Bool.and_eq_true] at ok
  exact Search.using_masks hj init (sound _ _) (sound _ _) ok.1 ok.2

end Rudin.Span.Wheel
