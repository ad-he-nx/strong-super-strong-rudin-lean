/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Chain

@[expose] public section


/-! A minimal violating interval obeys a *strict* prefix bound at every
positive depth. This gives a smaller tree than the non-strict bound in
Section 6 of the manuscript. All anchor witnesses stay inside the block. -/
namespace Rudin
open Finset

structure Band where
  J : ℕ
  T : ℕ
  R : ℕ
  B : ℕ
  K : ℕ
  deriving DecidableEq, Repr

namespace Band
variable (b : Band) (v : ℕ → ℕ)

def Valid : Prop :=
  0 < b.K ∧ b.J*b.R ≤ b.B+2*b.R ∧ b.J*b.R ≤ b.T+1+b.R ∧
  b.J*b.R+b.B ≤ 2*(b.T+1)

instance : Decidable b.Valid := by unfold Valid; infer_instance

def Dense (l r : ℕ) : Prop :=
  ∀ i, l ≤ i → i ≤ r → ∃ x y, l ≤ x ∧ x ≤ i ∧ i ≤ y ∧ y ≤ r ∧
    v i ≤ v x + b.T ∧ v y ≤ v i + b.T ∧ x + b.J ≤ y + 1

def Good (l r : ℕ) : Prop := v l + b.R*r ≤ v r + b.R*l + b.B

structure Minimal (l r : ℕ) : Prop where
  le : l ≤ r
  bad : ¬b.Good v l r
  smaller : ∀ i j, l ≤ i → i ≤ j → j ≤ r → j-i < r-l → b.Good v i j

variable {b v} {l r : ℕ}

theorem minimal_exists {n : ℕ} (h : ¬b.Good v 0 n) :
    ∃ l r, r ≤ n ∧ b.Minimal v l r := by
  classical
  let P (k : ℕ) := ∃ i j, i ≤ j ∧ j ≤ n ∧ j-i = k ∧ ¬b.Good v i j
  have he : ∃ k, P k := ⟨n,0,n,Nat.zero_le _,le_rfl,by omega,h⟩
  obtain ⟨i,j,hij,hj,hk,hbad⟩ := Nat.find_spec he
  refine ⟨i,j,hj,hij,hbad,?_⟩
  intro x y hix hxy hyj hlt
  by_contra hb
  exact Nat.find_min he (show y-x < Nat.find he by omega)
    ⟨x,y,hxy,hyj.trans hj,rfl,hb⟩

theorem Minimal.fast (h : b.Minimal v l r) (j : ℕ) (hj : 0 < j) (hr : l+j ≤ r) :
    v (l+j) < v l + b.R*j := by
  have ha := h.smaller (l+j) r (by omega) hr le_rfl (by omega)
  have hb := h.bad
  unfold Good at ha hb
  rw [Nat.mul_add] at ha
  omega

theorem Minimal.dense (h : b.Minimal v l r) (hb : b.Valid)
    (mono : ∀ i j, i ≤ j → j ≤ r → v i ≤ v j) : b.Dense v l r := by
  intro i hli hir
  let S := (Icc l r).filter (fun j => v i ≤ v j + b.T ∧ v j ≤ v i + b.T)
  have hi : i ∈ S := mem_filter.mpr ⟨mem_Icc.mpr ⟨hli,hir⟩,by omega,by omega⟩
  have hne : S.Nonempty := ⟨i,hi⟩
  let x := S.min' hne
  let y := S.max' hne
  obtain ⟨hx,hxl,_⟩ := mem_filter.mp (show x ∈ S from min'_mem S hne)
  obtain ⟨hy,_,hyr⟩ := mem_filter.mp (show y ∈ S from max'_mem S hne)
  have hlx := (mem_Icc.mp hx).1
  have hyr' := (mem_Icc.mp hy).2
  have hxi : x ≤ i := min'_le S i hi
  have hiy : i ≤ y := le_max' S i hi
  refine ⟨x,y,hlx,hxi,hiy,hyr',hxl,hyr,?_⟩
  by_contra! hsmall
  have hc := Nat.mul_le_mul_right b.R (show y+2 ≤ x+b.J by omega)
  have leftGap (hl : l < x) : v (x-1) + (b.T+1) ≤ v i := by
    by_contra! hn
    have := mono (x-1) i (by omega) hir
    have hx' : x-1 ∈ S := mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩, by omega,by omega⟩
    have : x ≤ x-1 := min'_le S _ hx'
    omega
  have rightGap (hr : y < r) : v i + (b.T+1) ≤ v (y+1) := by
    by_contra! hn
    have := mono i (y+1) (by omega) hr
    have hy' : y+1 ∈ S := mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,by omega,by omega⟩
    have : y+1 ≤ y := le_max' S _ hy'
    omega
  obtain ⟨_,h0,h1,h2⟩ := hb
  have hbad := h.bad
  unfold Good at hbad
  have hli' := mono l i hli hir
  have hir' := mono i r hir le_rfl
  rcases hlx.eq_or_lt with he|hl
  · rw [← he] at hc
    rcases hyr'.eq_or_lt with he|hr
    · rw [he] at hc
      linarith only [hc,h0,hli',hir',hbad]
    · have hright := h.smaller (y+1) r (by omega) hr le_rfl (by omega)
      unfold Good at hright
      linarith only [hc,h1,hli',hbad,hright,rightGap hr]
  · have hleft := h.smaller l (x-1) le_rfl (by omega) (by omega) (by omega)
    unfold Good at hleft
    have hx1 : b.R*(x-1)+b.R = b.R*x := by
      rw [← Nat.mul_succ,show (x-1).succ = x by omega]
    rcases hyr'.eq_or_lt with he|hr
    · rw [he] at hc
      linarith only [hc,h1,hir',hbad,hleft,hx1,leftGap hl]
    · have hright := h.smaller (y+1) r (by omega) hr le_rfl (by omega)
      unfold Good at hright
      linarith only [hc,h2,hbad,hleft,hright,hx1,leftGap hl,rightGap hr]

end Band
end Rudin
