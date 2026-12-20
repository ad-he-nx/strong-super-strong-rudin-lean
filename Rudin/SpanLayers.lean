/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.SpanSingle

@[expose] public section


/-!
Grouping roots by the exponent of two, as in Smith's OddSevenSelect.
Four classes and a tail suffice when the short cases are available.
Each byte gives an upper bound on the number of hits in one class.
The kernel checks every numerical inequality used to justify these bounds.
-/
namespace Rudin.Span.Layers
open RudinABC Finset
variable {n q a k d w : ℕ} {v : ℕ → ℕ}

def b0 (n : ℕ) := (0x4d4d4d4c4c4b4b4b4b4a49494949484847474747464645454545444443434343424141414140403f3f3f3f3e3d3d3d3d3c3c3b3b3b3b3a3a393939393838373737363635353535343433333332323131313130302f2f2f2f2e2e2d2d2d2d2c2c2b2b2b2a2a29292929282827272726262525252524242323232322222121212120201f1f1f1e1e1d1d1d1d1c1c1b1b1b1a1a19191919181817171717161615151515151515151515151515151515151515151515151515150c0c0b0b0b0b0a0a090909090808070707060605050500000000000000000000000000 >>> (8*n)) % 256

def b1 (n : ℕ) := (0x272726262626252525252525252524242423232323232323232222222121212121212121202020201f1f1f1f1f1f1f1f1e1e1e1d1d1d1d1d1d1d1d1c1c1c1b1b1b1b1b1b1b1b1a1a1a1a1919191919191919181818171717171717171716161615151515151515151515151515151515151515151515151515151515151515151515151515151515151515151515151515151515150c0c0c0c0b0b0b0b0b0b0b0a0a0a0a09090909090909090808080807070707070707060606060505050505050504040404040404040403030300000000000000000000000000 >>> (8*n)) % 256

def b2 (n : ℕ) := (0x15151515151515151515151515151515151515151515151515151515151515151515151515151515151515151515151515151515151515151515151515151515151515151515151515151515151515150c0c0c0c0c0c0c0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0a0a0a0a0a0a0a0a09090909090909090909090909090908080808080808070707070707070707070707070707070606060606060605050505050505050505050505050504040404040404040404040404040404040303030303030202020202020201010101010100000000000000000000000000 >>> (8*n)) % 256

def b3 (n : ℕ) := (0x90909090909090909090909090909090909090909090909090909090909080808080808080808080808080808080707070707070707070707070707070707070707070707070707070707070606060606060606060606060606060505050505050505050505050505050505050505050505050505050505050404040404040404040404040404040404040404040404040404040404040404040403030303030303030303030302020202020202020202020202020201010101010101010101010101010101010101010101010100000000000000000000000000 >>> (8*n)) % 256


def Allowed (n d k : ℕ) : Prop :=
  pos n < d*k ∨ (4 ≤ k ∧ (k ≤ 12 ∨ (35 ≤ n ∧ 21 ≤ k)) ∧ pos n < d*pos k)

instance (n d k : ℕ) : Decidable (Allowed n d k) := by unfold Allowed; infer_instance

set_option maxHeartbeats 3200000 in
theorem table : ∀ i : Fin 219, 13 ≤ i.val →
    Allowed i.val 8 (b0 i.val) ∧ Allowed i.val 32 (b1 i.val) ∧
    Allowed i.val 128 (b2 i.val) ∧ Allowed i.val 512 (b3 i.val) ∧
    b0 i.val + b1 i.val + b2 i.val + b3 i.val + (pos i.val/256+1) ≤ i.val := by
  decide +kernel

def group (n q a : ℕ) (v : ℕ → ℕ) (d t : ℕ) : Finset ℕ :=
  (range (n+1)).filter (fun i => (q*v i+a)%d=t)

theorem inside {i : ℕ} (h : i ∈ group n q a v d w) : i ≤ n :=
  Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp h).1)

theorem same (cp : d.Coprime q) (i : ℕ) (hi : i ∈ group n q a v d w)
    (j : ℕ) (hj : j ∈ group n q a v d w) : v i % d = v j % d :=
  Nat.ModEq.cancel_left_of_coprime cp
    (Nat.ModEq.add_right_cancel' a ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm))

theorem elementary (r : Rival n q a v) (cp : d.Coprime q) (hd : 0 < d)
    (width : pos n < d*k) : (group n q a v d w).card ≤ k := by
  let f (i : ℕ) := v i / d
  rw [←card_range k]
  apply Finset.card_le_card_of_injOn f
  · intro i hi
    apply mem_range.mpr
    apply (Nat.div_lt_iff_lt_mul hd).mpr
    rw [mul_comm]
    exact ((r.le (inside hi) le_rfl).trans r.short).trans_lt width
  · intro x hx y hy e
    have ex := Nat.mod_add_div (v x) d
    change v x / d = v y / d at e
    rw [same cp _ hx _ hy,e,Nat.mod_add_div] at ex
    rcases lt_trichotomy x y with hxy|hxy|hxy
    · exact False.elim ((r.rise x y hxy (inside hy)).ne ex.symm)
    · exact hxy
    · exact False.elim ((r.rise y x hxy (inside hx)).ne ex)

theorem scale (r : Rival n q a v) (hw : 0 < w) (de : d = 8*w)
    {i : ℕ} (hi : i ∈ group n q a v d w) :
    effectiveStep ((q:ℤ)*d) ((q:ℤ)*(↑(v i%d):ℤ)+a) = 8*q := by
  have hm : (q*(v i%d)+a)%d=w := by
    have e : (q*(v i%d)+a)%d=(q*v i+a)%d :=
      (Nat.ModEq.refl q |>.mul (Nat.mod_modEq _ _)).add_right _
    exact e.trans (mem_filter.mp hi).2
  have hc : Nat.Coprime (q*(v i%d)+a) q :=
    ((Nat.coprime_mul_left_add_right _ _ _).mpr (coprime r)).symm
  have hg : Nat.gcd (q*(v i%d)+a) (q*d) = w := by
    have hw' : Nat.gcd d (q*(v i%d)+a) = w := by
      rw [Nat.gcd_rec,hm,Nat.gcd_eq_left (by rw [de]; exact dvd_mul_left _ _)]
    apply Nat.dvd_antisymm
    · have cop := hc.of_dvd_left (Nat.gcd_dvd_left (q*(v i%d)+a) (q*d))
      exact (Nat.dvd_gcd (cop.dvd_of_dvd_mul_left (Nat.gcd_dvd_right _ _))
        (Nat.gcd_dvd_left _ _)).trans (dvd_of_eq hw')
    · have h₁ : w ∣ q*(v i%d)+a := hw' ▸ Nat.gcd_dvd_right _ _
      exact Nat.dvd_gcd h₁ (dvd_mul_of_dvd_right (by rw [de];exact dvd_mul_left _ _) _)
  rw [effectiveStep,← Nat.cast_mul,← Nat.cast_mul,← Nat.cast_add,Int.gcd_natCast_natCast,
    Int.natAbs_natCast,hg,de,←mul_assoc,Nat.mul_div_cancel _ hw,mul_comm]

def Big (s : ℕ) : Prop := 4*10^23 ≤ s ∧ 18 ≤ s.primeFactors.card

theorem clear_even (hd : 8 ∣ d) (hk : 21 ≤ k) (small : ¬ Big d) : Clear k d := by
  intro Q A u he t
  by_cases large : 219 ≤ k
  · exact excludes large t
  have hq : (d:ℤ) = Q := he ▸ Int.natAbs_of_nonneg (by have := t.step; omega)
  have ha : (A.natAbs:ℤ) = A := Int.natAbs_of_nonneg (by have := t.positive; omega)
  have nr : Rival k d A.natAbs u := by rwa [hq,ha]
  exact small ((short_step nr hd (by omega) (by omega)).2.2 hk)

theorem bound (init : Initial 13) (r : Rival n q a v)
    (light : 35 ≤ n → ¬ Big (8*q)) (cp : d.Coprime q)
    (hw : 0 < w) (de : d = 8*w) (cap : Allowed n d k) : (group n q a v d w).card ≤ k := by
  have hd : 0 < d := by omega
  rcases cap with t | ⟨hk,small,t⟩
  · exact elementary r cp hd t
  apply Exact.class_at r hk hd t _ (fun _ h => inside h) (same cp)
  intro i hi
  rw [scale r hw de hi]
  rcases small with le|⟨h,lt⟩
  · exact fun _ _ _ _ z => init k hk (by omega) z
  exact clear_even (dvd_mul_right _ _) lt (light h)

set_option maxHeartbeats 1800000 in
theorem square_split {m : ℕ} (h : IsSquare m) :
    m%8=1 ∨ m%32=4 ∨ m%128=16 ∨ m%512=64 ∨ m%256=0 := by
  obtain ⟨x,rfl⟩ := h
  have test : ∀ i : Fin 512, let z := i.val*i.val%512
    z%8=1 ∨ z%32=4 ∨ z%128=16 ∨ z=64 ∨ z%256=0 := by decide +kernel
  have ht := test ⟨x%512,by omega⟩
  dsimp only at ht
  rw [←Nat.mul_mod x x 512] at ht
  simpa only [Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 512),
    Nat.mod_mod_of_dvd _ (by decide : 32 ∣ 512),Nat.mod_mod_of_dvd _ (by decide : 128 ∣ 512),
    Nat.mod_mod_of_dvd _ (by decide : 256 ∣ 512)] using ht

theorem odd_obstruction (init : Initial 13) (r : Rival n q a v) (odd : Odd q) :
    35 ≤ n ∧ Big (8*q) := by
  by_contra fail
  have light : 35 ≤ n → ¬ Big (8*q) := fun h u => fail ⟨h,u⟩
  have lo : 13 ≤ n := le_of_not_gt fun h => init _ r.many h r
  have hi : n < 219 := lt_of_not_ge (fun h => excludes h r)
  have cq := Nat.coprime_two_left.mpr odd
  obtain ⟨t₀,t₁,t₂,t₃,total⟩ := table ⟨n,hi⟩ lo
  let S := group n q a v
  have h₀ : (S 8 1).card ≤ b0 n := bound init r light (cq.pow_left 3) (by decide) rfl t₀
  have h₁ : (S 32 4).card ≤ b1 n := bound init r light (cq.pow_left 5) (by decide) rfl t₁
  have h₂ : (S 128 16).card ≤ b2 n := bound init r light (cq.pow_left 7) (by decide) rfl t₂
  have h₃ : (S 512 64).card ≤ b3 n := bound init r light (cq.pow_left 9) (by decide) rfl t₃
  have ht : (S 256 0).card ≤ pos n/256+1 :=
    elementary r (cq.pow_left 8) (by decide) (by omega)
  have sub : range (n+1) ⊆ S 8 1 ∪ S 32 4 ∪ S 128 16 ∪ S 512 64 ∪ S 256 0 := by
    intro i hi
    simp only [S,group,mem_union,mem_filter,hi,true_and]
    have := square_split (natural_hit r (i:=i) (by have := mem_range.mp hi; omega))
    tauto
  have bound := card_le_card sub
  rw [card_range] at bound
  have combine {a b : Finset ℕ} {k l : ℕ} (u : a.card ≤ k) (v : b.card ≤ l) :
      (a ∪ b).card ≤ k+l := (card_union_le _ _).trans (Nat.add_le_add u v)
  have all := combine (combine (combine (combine h₀ h₁) h₂) h₃) ht
  exact (Nat.not_succ_le_self n) (bound.trans (all.trans total))

end Rudin.Span.Layers
