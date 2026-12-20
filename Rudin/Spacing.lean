/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Residues
public import Rudin.Targets

@[expose] public section


/-! A sharper elementary alternative to the small-modulus scan.
The parameter k is the number of full modulus lengths in the root interval. -/
namespace Rudin
open RudinABC Finset
variable {n : ℕ} {a q : ℤ} {v : ℕ → ℕ}

theorem Chain.roots (c : Chain n q a v) (hq : 0 < q) :
    ∃ x : ℕ → ℕ, (∀ i, i ≤ n → (x i:ℤ)^2 = q*(v i:ℤ)+a) ∧
      (∀ i j, i < j → j ≤ n → x i < x j) := by
  have H (i : ℕ) : ∃ t : ℕ, i ≤ n → (t:ℤ)^2 = q*(v i:ℤ)+a := by
    by_cases h : i ≤ n
    · obtain ⟨t,ht⟩ := square_as_nat (c.hit i h)
      exact ⟨t, fun _ => ht⟩
    · exact ⟨0,fun h' => (h h').elim⟩
  choose x hx using H
  refine ⟨x,hx,?_⟩
  intro i j hij hj
  have h : (x i:ℤ)^2 < (x j:ℤ)^2 := by
    rw [hx i (hij.le.trans hj), hx j hj]
    exact add_lt_add_left (mul_lt_mul_of_pos_left (by exact_mod_cast c.rise i j hij hj) hq) _
  by_contra! hle
  exact h.not_ge (by exact_mod_cast Nat.pow_le_pow_left hle 2)

theorem Chain.packing (c : Chain n q a v) (hq : 0 < q) :
    ∃ k : ℕ, q.natAbs*k^2 ≤ v n ∧ n+1 ≤ residueCount q.natAbs a * (k+1) := by
  obtain ⟨x,hx,hm⟩ := c.roots hq
  let t := q.natAbs
  have ht : 0 < t := Int.natAbs_pos.mpr hq.ne'
  have ht' : (t:ℤ) = q := Int.natAbs_of_nonneg hq.le
  let _ : NeZero t := ⟨ht.ne'⟩
  have hle (i j : ℕ) (h : i ≤ j) (hj : j ≤ n) : x i ≤ x j := by
    rcases h.eq_or_lt with rfl|hl
    · exact le_rfl
    · exact (hm i j hl hj).le
  let k := (x n - x 0)/t
  have hl (i : ℕ) (hi : i ≤ n) : x 0 ≤ x i := hle 0 i (Nat.zero_le _) hi
  refine ⟨k,?_,?_⟩
  · have hb : (x n - x 0)^2 ≤ t * v n := by
      have h0 := hx 0 (Nat.zero_le _)
      rw [c.start,Nat.cast_zero,mul_zero,zero_add] at h0
      have hlt : (x 0:ℤ) ≤ x n := by exact_mod_cast hl n le_rfl
      have H : ((x n : ℤ) - x 0)^2 ≤ (t:ℤ)*v n := by
        rw [ht']
        nlinarith [hx n le_rfl,mul_nonneg (Int.natCast_nonneg (x 0)) (sub_nonneg.mpr hlt)]
      exact_mod_cast (show ((↑(x n - x 0) : ℤ))^2 ≤ (t:ℤ)*v n by rwa [Nat.cast_sub (hl n le_rfl)])
    have hk : t*k ≤ x n - x 0 := Nat.mul_div_le _ _
    have hh := (Nat.pow_le_pow_left hk 2).trans hb
    apply Nat.le_of_mul_le_mul_left _ ht
    change t*(t*k^2) ≤ t*v n
    rw [show t*(t*k^2)=(t*k)^2 by ring]
    exact hh
  · change n+1 ≤ residueCount t a * (k+1)
    rw [residueCount_eq,← card_range (k+1), ← card_product,← card_range (n+1)]
    let f := fun i : ℕ => ((x i : ZMod t), (x i - x 0)/t)
    apply card_le_card_of_injOn f
    · intro i hi
      have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
      have hs := congrArg (fun z : ℤ => (z:ZMod t)) (hx i hi')
      simp only [Int.cast_pow,Int.cast_add,Int.cast_mul,Int.cast_natCast] at hs
      have hzero : (q:ZMod t) = 0 := by rw [← ht',Int.cast_natCast,ZMod.natCast_self]
      rw [hzero,zero_mul,zero_add] at hs
      exact mem_product.mpr ⟨(mem_residueSet _ _ _).mpr hs,mem_range.mpr
        (Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.sub_le_sub_right (hle i n hi' le_rfl) _)))⟩
    · intro i hi j hj he
      have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
      have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
      have h₁ : (x i:ZMod t) = (x j:ZMod t) := congrArg Prod.fst he
      have h₂ : (x i-x 0)/t = (x j-x 0)/t := congrArg Prod.snd he
      have h₃ := congrArg (fun z : ZMod t => z-(x 0:ZMod t)) h₁
      rw [← Nat.cast_sub (hl i hi'),← Nat.cast_sub (hl j hj')] at h₃
      have hh := Nat.mod_add_div (x i - x 0) t
      rw [(ZMod.natCast_eq_natCast_iff' _ _ _).mp h₃,h₂,Nat.mod_add_div] at hh
      have := hl i hi'
      have := hl j hj'
      rcases lt_trichotomy i j with hij|hij|hij
      · have := hm i j hij hj'; omega
      · exact hij
      · have := hm j i hij hi'; omega

private theorem squeeze {m t r k A B C D : ℕ} (_ht : 0 < t)
    (hspan : 8*(t*k^2) < 3*m^2) (hm : m ≤ r*(k+1))
    (hr : A*r^2 ≤ B*t) (hk : C*(k+1) ≤ D*k)
    (hA : 0 < A) (hC : 0 < C) (h : 3*B*D^2 ≤ 8*A*C^2) : False := by
  have h₁ := Nat.mul_lt_mul_of_pos_left hspan (show 0 < A*C^2 by positivity)
  have h₂ := Nat.pow_le_pow_left (show C*m ≤ r*(D*k) from calc
    C*m ≤ C*(r*(k+1)) := Nat.mul_le_mul_left _ hm
    _ = r*(C*(k+1)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hk) 2
  have h₃ := Nat.mul_le_mul_right (3*(D*k)^2) hr
  have h₄ := Nat.mul_le_mul_right (t*k^2) h
  nlinarith only [h₁, Nat.mul_le_mul_left (3*A) h₂, h₃, h₄]

theorem packing_zero {m t k : ℕ} (ht : 0 < t) (h24 : t ≠ 24) (hm : 145 ≤ m)
    (hspan : 8*(t*k^2) < 3*m^2) (hc : m ≤ capacity t*(k+1)) : k = 0 := by
  by_contra! hk
  obtain ⟨i,hi⟩ := capacity_pow t
  rcases lt_trichotomy i 5 with hl|hl|hl
  · have hu : capacity t ≤ 16 := hi.trans_le (Nat.pow_le_pow_right (by decide : 0<2)
      (show i ≤ 4 by omega))
    have hb := hc.trans (Nat.mul_le_mul_right _ hu)
    exact squeeze ht hspan hc (runnerUp t ht h24) (C:=9) (D:=10) (by omega)
      (by decide) (by decide) (by decide)
  · have hu : capacity t = 32 := by rw [hi,hl]; decide
    have hh := third t ht
    rw [hu] at hh
    rw [hu] at hc
    exact squeeze ht hspan hc (A:=4) (B:=5) (by omega) (C:=3) (D:=4) (by omega)
      (by decide) (by decide) (by decide)
  · have hu : 64 ≤ capacity t := by
      rw [hi]; exact Nat.pow_le_pow_right (by decide : 0<2) (show 6 ≤ i by omega)
    have hh := fourth t ht
    have he := Nat.mul_le_mul_right (capacity t ^ 2) (Nat.pow_le_pow_left hu 2)
    rw [show capacity t ^ 4 = capacity t^2 * capacity t^2 by ring] at hh
    exact squeeze ht hspan hc (A:=16) (B:=9) (by omega) (C:=1) (D:=2) (by omega)
      (by decide) (by decide) (by decide)

/-- Every potential rival with at least 145 hits has at least that many
distinct root residues. No height assumption or finite search is used. -/
theorem Rival.residues (r : Rival n q a v) (hn : 144 ≤ n) :
    n+1 ≤ residueCount q.natAbs a := by
  have hq : 0 < q := by have := r.step; omega
  have ht := Int.natAbs_pos.mpr hq.ne'
  have h24 : q.natAbs ≠ 24 := by have := r.other; omega
  obtain ⟨k,hk,hc⟩ := r.packing hq
  have hsp := (Nat.mul_le_mul_left 8 (hk.trans r.short)).trans_lt (pos_bound n)
  have hcap := residue_le_capacity q.natAbs ht a (by
    rw [Int.natAbs_of_nonneg hq.le]; exact r.primitive)
  have h0 := packing_zero ht h24 (by omega : 145 ≤ n+1) hsp
    (hc.trans (Nat.mul_le_mul_right _ hcap))
  simpa [h0] using hc

theorem Rival.quartic (r : Rival n q a v) (hn : 144 ≤ n) :
    (n+1)^4 ≤ 2304*q.natAbs := by
  have hq : 0 < q := by have := r.step; omega
  have ht := Int.natAbs_pos.mpr hq.ne'
  have hcap := residue_le_capacity q.natAbs ht a (by
    rw [Int.natAbs_of_nonneg hq.le]; exact r.primitive)
  exact (Nat.pow_le_pow_left ((r.residues hn).trans hcap) 4).trans (fourth _ ht)

theorem Rival.big_step (r : Rival n q a v) (hn : 144 ≤ n) :
    (3*(n+1))^2 < q.natAbs := by
  have hh := r.quartic hn
  have h := Nat.mul_le_mul_right ((n+1)^2) (Nat.pow_le_pow_left (show 145 ≤ n+1 by omega) 2)
  nlinarith only [h,hh,show 0 < (n+1)^2 by positivity]

end Rudin
