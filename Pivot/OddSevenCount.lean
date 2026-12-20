module

public import Pivot.WindowClasses

@[expose] public section

/-!
Seven exact valuations and the residual tail. We filter square values directly by powers of four.
The quotient injection bounds the tail even if there is no deep mark.
-/
set_option autoImplicit false
noncomputable section

namespace RudinOddSeven

def deep {K : ℕ} (g : Fin K → ℕ) (j : ℕ) : Finset (Fin K) :=
  Finset.univ.filter fun i => 4^j ∣ g i

def layer {K : ℕ} (g : Fin K → ℕ) (j : ℕ) : Finset (Fin K) :=
  (deep g j).filter fun i => ¬ 4^(j+1) ∣ g i

theorem split_layer {K : ℕ} (g : Fin K → ℕ) (j : ℕ) :
    (layer g j).card + (deep g (j+1)).card = (deep g j).card := by
  have sub (i : Fin K) (h : 4^(j+1) ∣ g i) : 4^j ∣ g i :=
    (Nat.pow_dvd_pow 4 (Nat.le_succ j)).trans h
  have eqn : (deep g j).filter (fun i => 4^(j+1) ∣ g i) = deep g (j+1) := by
    ext i
    simp only [deep,Finset.mem_filter,Finset.mem_univ,true_and]
    exact ⟨fun h => h.2,fun h => ⟨sub i h,h⟩⟩
  have h := (deep g j).card_filter_add_card_filter_not (fun i => 4^(j+1) ∣ g i)
  rw [eqn,add_comm] at h
  exact h

theorem layer_count {K : ℕ} (g : Fin K → ℕ) :
    (layer g 0).card + ((layer g 1).card + ((layer g 2).card +
      ((layer g 3).card + ((layer g 4).card + ((layer g 5).card +
      ((layer g 6).card + (deep g 7).card)))))) = K := by
  rw [split_layer g 6,split_layer g 5,split_layer g 4,split_layer g 3,
    split_layer g 2,split_layer g 1,split_layer g 0]
  simp [deep]

/-- All these indices occupy one residue modulo 4^7. In the given window,
their quotients occupy at most the integers 0 through floor(K/20). -/
theorem deep_bound {K q a : ℕ} (few : K ≤ 1999) (odd : Odd q)
    (n : Fin K → ℕ) (mono : StrictMono n) (thin : ∀ i, 8*n i < 3*K^2) :
    20*(deep (fun i => q*n i+a) 7).card ≤ K+20 := by
  let I := deep (fun i => q*n i+a) 7
  let f : Fin K → ℕ := fun i => n i / 4^7
  have cp : Nat.Coprime (4^7) q := ((Nat.coprime_two_left.mpr odd).pow_left 2).pow_left 7
  have rem (i : Fin K) (hi : i ∈ I) : (q*n i+a)%4^7 = 0 :=
    Nat.dvd_iff_mod_eq_zero.mp (Finset.mem_filter.mp hi).2
  have inject : Set.InjOn f (↑I : Set (Fin K)) := by
    intro i hi j hj eqn
    have sum : q*n i+a ≡ q*n j+a [MOD 4^7] := (rem i hi).trans (rem j hj).symm
    have same : n i%4^7 = n j%4^7 :=
      Nat.ModEq.cancel_left_of_coprime cp (Nat.ModEq.add_right_cancel' a sum)
    change n i / 4^7 = n j / 4^7 at eqn
    have rep := Nat.mod_add_div (n i) (4^7)
    rw [same,eqn,Nat.mod_add_div] at rep
    exact mono.injective rep.symm
  have sub : I.image f ⊆ Finset.range (K/20+1) := by
    intro t ht
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ht
    apply Finset.mem_range.mpr
    have kn : K^2 ≤ 1999*K := by
      rw [pow_two]
      exact Nat.mul_le_mul_right K few
    have g := Nat.mul_div_le (n i) 16384
    have h := thin i
    change n i / 16384 < K/20+1
    omega
  have h := Finset.card_le_card sub
  rw [Finset.card_image_of_injOn inject,Finset.card_range] at h
  change 20*I.card ≤ K+20
  omega

theorem two_four (j : ℕ) : ((2:ℕ)^j)^2 = 4^j := by
  calc
    _ = ((2:ℕ)^2)^j := by rw [← pow_mul,← pow_mul,Nat.mul_comm j 2]
    _ = _ := rfl

theorem relax {K z j : ℕ} (short : 8*4^j*z^2 < K^2) :
    25*(2^j*z) < 9*K := by
  have sm : 8*(2^j*z)^2 < K^2 := by
    rw [mul_pow,two_four,← mul_assoc]
    exact short
  apply lt_of_not_ge
  intro bad
  have sq := Nat.pow_le_pow_left bad 2
  rw [mul_pow 9,mul_pow 25] at sq
  change 81*K^2 ≤ 625*(2^j*z)^2 at sq
  omega

/-- The selected density is non-strict. A failure at a class with at
least 13 hits is strict, which suffices for the rational relaxation. -/
theorem select_size {K tail : ℕ} (z : ℕ → ℕ) (many : 220 ≤ K)
    (total : z 0 + (z 1 + (z 2 + (z 3 + (z 4 + (z 5 + (z 6 + tail)))))) = K)
    (small : 20*tail ≤ K+20) :
    ∃ j : ℕ, j < 7 ∧ 13 ≤ z j ∧ K^2 ≤ 8*4^j*(z j)^2 := by
  by_contra bad
  have bound (j : ℕ) (hj : j < 7) :
      25*(2^j*z j) ≤ 9*K + 25*(2^j*(if j < 3 then 0 else 12)) := by
    by_cases h : 13 ≤ z j
    · have l := relax (j:=j) (z:=z j) (K:=K)
        (lt_of_not_ge fun good => bad ⟨j,hj,h,good⟩)
      exact l.le.trans (Nat.le_add_right _ _)
    have h0 : z j ≤ 12 := by omega
    by_cases low : j < 3
    · have power : 2^j ≤ (4:ℕ) :=
        Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show j ≤ 2 by omega)
      have e := Nat.mul_le_mul power h0
      rw [if_pos low,mul_zero,mul_zero,add_zero]
      omega
    rw [if_neg low]
    exact (Nat.mul_le_mul_left 25 (Nat.mul_le_mul_left (2^j) h0)).trans (Nat.le_add_left _ _)
  have h0 : 25*(1*z 0) ≤ 9*K+0 := bound 0 (by decide)
  have h1 : 25*(2*z 1) ≤ 9*K+0 := bound 1 (by decide)
  have h2 : 25*(4*z 2) ≤ 9*K+0 := bound 2 (by decide)
  have h3 : 25*(8*z 3) ≤ 9*K+2400 := bound 3 (by decide)
  have h4 : 25*(16*z 4) ≤ 9*K+4800 := bound 4 (by decide)
  have h5 : 25*(32*z 5) ≤ 9*K+9600 := bound 5 (by decide)
  have h6 : 25*(64*z 6) ≤ 9*K+19200 := bound 6 (by decide)
  -- Multipliers 64,32,...,1 on these seven lines give 1143*K+76800.
  -- The tail costs at most 80*K+1600 on the same scale.
  have clash : 377*K ≤ 78400 := by
    linarith only [h0,h1,h2,h3,h4,h5,h6,total,small]
  omega

end RudinOddSeven
