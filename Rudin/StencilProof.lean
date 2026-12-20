/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Stencil

@[expose] public section


namespace Rudin.Stencil

variable {q c i n b k : ℕ} {v : ℕ → ℕ} {ms : List Mask}

theorem Mask.sound {s : Mask} (hv : s.valid q = true) (hi : i < 377)
    (hs : IsSquare (q*i+c)) : (s.bits >>> (c*s.inv%s.p)).testBit i = true := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hv
  obtain ⟨⟨⟨hp,hq⟩,hr⟩,ht⟩ := hv
  have hp' : 0 < s.p := by omega
  have hinv : q*s.inv ≡ 1 [MOD s.p] := by
    change q*s.inv%s.p = 1%s.p
    rw [Nat.mod_eq_of_lt hp,hq]
  let j := c*s.inv%s.p
  have hj : j < s.p := Nat.mod_lt _ hp'
  have he : q*(j+i) ≡ q*i+c [MOD s.p] := by
    rw [mul_add,add_comm]
    apply Nat.ModEq.add_left
    calc
      _ ≡ q*(c*s.inv) [MOD s.p] := (Nat.mod_modEq _ _).mul_left _
      _ = c*(q*s.inv) := by ring
      _ ≡ c*1 [MOD s.p] := hinv.mul_left _
      _ = c := mul_one c
  obtain ⟨x,hx⟩ := hs
  have he' : q*(j+i)%s.p = (x%s.p*(x%s.p))%s.p := by
    rw [hx] at he
    exact he.trans (((Nat.mod_modEq x s.p).mul (Nat.mod_modEq x s.p)).symm)
  have hc := List.all_eq_true.mp hr (x%s.p) (List.mem_range.mpr (Nat.mod_lt x hp'))
  have hb := List.all_eq_true.mp ht (j+i) (List.mem_range.mpr (by omega))
  rw [Nat.testBit_shiftRight]
  change s.bits.testBit (j+i) = true
  simpa only [he',hc,Bool.not_true,Bool.false_or] using hb

theorem keep_sound (hv : ms.all (Mask.valid q) = true) (hi : i < 377)
    (hs : IsSquare (q*i+c)) : (keep c ms).testBit i = true := by
  induction ms with
  | nil => rw [keep,Nat.testBit_two_pow_sub_one,decide_eq_true hi]
  | cons s t ih =>
    rw [List.all_cons,Bool.and_eq_true] at hv
    rw [keep,Nat.testBit_and,Mask.sound hv.1 hi hs,ih hv.2,Bool.true_and]

theorem thin_sound {m : ℕ} (ht : thin k m = true)
    (hr : ∀ i j, i < j → j ≤ k → v i < v j) (hh : ∀ i, i ≤ k → m.testBit (v i) = true) :
    False := by
  induction k generalizing m with
  | zero =>
    rw [thin,beq_iff_eq] at ht
    simpa [ht] using hh 0 le_rfl
  | succ k ih =>
    rw [thin] at ht
    have hu : v (k+1) ≤ m.log2 := by
      by_contra! h
      have hl := Nat.testBit_lt_two_pow (x:=m) (i:=v (k+1))
        (lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by decide) h))
      exact Bool.false_ne_true (hl.symm.trans (hh _ le_rfl))
    apply ih ht (fun i j h h' => hr i j h (by omega))
    intro i hi
    have hl := lt_of_lt_of_le (hr i _ (by omega) le_rfl) hu
    rw [Nat.testBit_mod_two_pow,decide_eq_true hl,hh i (by omega),Bool.true_and]

theorem first_bound {q : ℤ} {a : ℤ} (r : Rival n q a v) (hf : FirstAt q n)
    (hl : 12 ≤ n) (hu : n < 32) : 0 < v 1 ∧ v 1 ≤ 30 := by
  have he : firstLimit n ≤ 30 := by interval_cases n <;> decide
  exact ⟨(r.first_gap hf).1,(r.first_gap hf).2.trans he⟩

theorem reject (r : Rival n (q:ℤ) ((b:ℤ)^2) v) (hf : FirstAt q n)
    (hb : 0 < b) (hb' : b < q) (hl : 12 ≤ n) (hu : n < 32) (ht : run q ms = true) : False := by
  rw [run,Bool.and_eq_true] at ht
  obtain ⟨hd,hg⟩ := first_bound r hf hl hu
  obtain ⟨u,hup,he⟩ := r.first_roots
  rw [Int.natAbs_natCast] at he
  have h₀ := List.all_eq_true.mp ht.2 (v 1) (List.mem_range'_1.mpr ⟨hd,by omega⟩)
  have h₁ : u ≤ (q*v 1).sqrt := Nat.le_sqrt.mpr (by
    rw [he];exact Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
  have h₂ := List.all_eq_true.mp h₀ u (List.mem_range'_1.mpr ⟨hup,by omega⟩)
  have hgcd : Nat.gcd (b*b) q = 1 := by
    simpa [Int.gcd_def,sq,Int.natAbs_mul] using Int.isCoprime_iff_gcd_eq_one.mp r.primitive
  have hm : q*v 1%u = 0 := Nat.mod_eq_zero_of_dvd ⟨_,he⟩
  have hdv : q*v 1/u = u+2*b := by rw [he,Nat.mul_div_cancel_left _ hup]
  simp only [hm,hdv,show (u+2*b-u)%2=0 by omega,show (u+2*b-u)/2=b by omega,
    and_self,↓reduceIte,test,hb,hb',hgcd,Bool.and_eq_true] at h₂
  have hit (i : ℕ) (hi : i ≤ n) : (keep (b*b) ms).testBit (v i) = true := by
    have hv := (r.le hi le_rfl).trans (r.short.trans
      (pos_strict.monotone (by omega : n ≤ 31)))
    rw [show pos 31 = 376 by decide] at hv
    apply keep_sound ht.1 (by omega)
    rw [←RudinABC.isSquare_intNatCast_iff,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,←sq]
    exact r.hit _ hi
  by_cases hn : 16 ≤ n
  · exact thin_sound h₂.1 (v:=v) (fun i j h h' => r.rise i j h (by omega))
      (fun i hi => hit i (by omega))
  apply thin_sound h₂.2 (v:=v) (fun i j h h' => r.rise i j h (by omega))
  intro i hi
  have hv := (r.le (by omega : i ≤ n) le_rfl).trans (r.short.trans
    (pos_strict.monotone (by omega : n ≤ 15)))
  rw [show pos 15 = 92 by decide] at hv
  rw [Nat.testBit_mod_two_pow,decide_eq_true (by omega : v i < 93),hit i (by omega),Bool.true_and]

end Rudin.Stencil
