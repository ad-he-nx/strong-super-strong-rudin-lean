module

public import Pivot.SmallWideMasks
public import Pivot.SmallWideTurnEmbed

@[expose] public section

/-!
Algebraic interpretation of the kernel's packed quartets. A collection
of cleared shapes certifies the OR of the packed bits. No inverse
normalizer, distinctness hypothesis or counting assumption is needed.
-/
set_option autoImplicit false
namespace RudinSmall.Dual

def bitAddress (B C D : ℕ) : ℕ := offset B C + (109-D)

private def slot (B C : ℕ) : ℕ := (C-2)*(C-1)/2 + (B-1)

private theorem slot_lt {B C b c : ℕ} (B0 : 0 < B) (BC : B < C) (lt : C < c) :
    slot B C < slot b c := by
  have c2 : 2 ≤ C := by omega
  have eqn : (C-1)*C = (C-2)*(C-1)+2*(C-1) := by
    calc
      _ = (C-1)*((C-2)+2) := by rw [Nat.sub_add_cancel c2]
      _ = _ := by ring
  have le : (C-1)*C ≤ (c-2)*(c-1) :=
    Nat.mul_le_mul (by omega) (by omega)
  unfold slot
  omega

/-- Full rows have stride 110. Valid triangular row indices do not alias. -/
theorem bitAddress_unique {B C D b c d : ℕ}
    (B0 : 0 < B) (BC : B < C) (D109 : D ≤ 109)
    (b0 : 0 < b) (bc : b < c) (d109 : d ≤ 109)
    (eqn : bitAddress B C D = bitAddress b c d) : B = b ∧ C = c ∧ D = d := by
  change 110*slot B C + (109-D) = 110*slot b c + (109-d) at eqn
  have same : slot B C = slot b c := by omega
  have last : D = d := by omega
  have mid : C = c := by
    rcases lt_trichotomy C c with lt | e | gt
    · exact False.elim ((slot_lt (b:=b) B0 BC lt).ne same)
    · exact e
    · exact False.elim ((slot_lt (b:=B) b0 bc gt).ne same.symm)
  subst c
  unfold slot at same
  exact ⟨by omega,rfl,last⟩

/-- A certificate for every used absolute position in the packed integer. -/
def PackedOK (G : ℕ) : Prop :=
  ∀ B C D : ℕ, 0 < B → B < C → C < D → D ≤ 109 →
    G.testBit (bitAddress B C D) = true → WideTurnForbidden B C D

theorem PackedOK.empty : PackedOK 0 := by
  intro B C D _ _ _ _ bit
  rw [Nat.zero_testBit] at bit
  contradiction

theorem PackedOK.merge {A B : ℕ} (a : PackedOK A) (b : PackedOK B) :
    PackedOK (A ||| B) := by
  intro X Y Z x xy yz z bit
  rw [Nat.testBit_or,Bool.or_eq_true_iff] at bit
  exact bit.elim (a X Y Z x xy yz z) (b X Y Z x xy yz z)

/-- A sparser query mask also works. This form needs just one large
integer equality in the kernel, even if the proof was split into chunks. -/
theorem PackedOK.restrict {A G : ℕ} (ok : PackedOK A) (subset : G ||| A = A) :
    PackedOK G := by
  intro X Y Z x xy yz z bit
  apply ok X Y Z x xy yz z
  have e := congrArg (fun n : ℕ => n.testBit (bitAddress X Y Z)) subset
  change (G ||| A).testBit (bitAddress X Y Z) = A.testBit (bitAddress X Y Z) at e
  rw [Nat.testBit_or,bit,Bool.true_or] at e
  exact e.symm

def markBit (B C D : ℕ) : ℕ := (2^1-1) <<< bitAddress B C D

theorem markBit_ok {B C D : ℕ} (B0 : 0 < B) (BC : B < C) (D109 : D ≤ 109)
    (proof : WideTurnForbidden B C D) : PackedOK (markBit B C D) := by
  intro b c d b0 bc _ d109 bit
  rw [markBit,Nat.testBit_shiftLeft,Nat.testBit_two_pow_sub_one,Bool.and_eq_true,
    decide_eq_true_eq,decide_eq_true_eq] at bit
  have eqn : bitAddress B C D = bitAddress b c d := by omega
  obtain ⟨rfl,rfl,rfl⟩ := bitAddress_unique B0 BC D109 b0 bc d109 eqn
  exact proof

def orientedBits (b c d h : ℕ) : ℕ :=
  markBit (h*b) (h*c) (h*d) ||| markBit (h*d-h*c) (h*d-h*b) (h*d)

theorem orientedBits_ok {b c d h : ℕ} (b0 : 0 < b) (bc : b < c)
    (cd : c < d) (d0 : d ≤ 50) (h0 : 0 < h) (cap : h*d ≤ 109) (proof : WideExcluded b c d h) :
    PackedOK (orientedBits b c d h) := by
  have x := Nat.mul_pos h0 b0
  have y := Nat.mul_lt_mul_of_pos_left bc h0
  have z := Nat.mul_lt_mul_of_pos_left cd h0
  unfold orientedBits
  apply PackedOK.merge
  · apply markBit_ok x y cap
    exact ⟨b,c,d,h,b0,bc,cd,d0,h0,rfl,Or.inl ⟨rfl,rfl⟩,proof⟩
  · apply markBit_ok (B:=h*d-h*c) (C:=h*d-h*b) (by omega) (by omega) cap
    exact ⟨b,c,d,h,b0,bc,cd,d0,h0,rfl,Or.inr ⟨by omega,by omega⟩,proof⟩

def dilationBits (b c d : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => orientedBits b c d (k+1) ||| dilationBits b c d k

theorem wide_dilations {b c d : ℕ} (core : WideCore b c d)
    (k : ℕ) (cap : k*d ≤ 109) : PackedOK (dilationBits b c d k) := by
  obtain ⟨b0,bc,cd,d0,proof⟩ := core
  induction k with
  | zero => exact PackedOK.empty
  | succ k ih =>
    rw [dilationBits]
    exact (orientedBits_ok b0 bc cd d0 (Nat.succ_pos k) cap (proof _ (Nat.succ_pos k) cap)).merge
      (ih ((Nat.mul_le_mul_right d (Nat.le_succ k)).trans cap))

def coreBits (b c d : ℕ) : ℕ := dilationBits b c d (109/d)

theorem wide_packed {b c d : ℕ} (core : WideCore b c d) :
    PackedOK (coreBits b c d) := wide_dilations core _ (Nat.div_mul_le_self 109 d)

def tableBits : List (ℕ × ℕ × ℕ) → ℕ
  | [] => 0
  | r::rs => coreBits r.1 r.2.1 r.2.2 ||| tableBits rs

def TableClear : List (ℕ × ℕ × ℕ) → Prop
  | [] => True
  | r::rs => WideCore r.1 r.2.1 r.2.2 ∧ TableClear rs

theorem table_of_cores {T : List (ℕ × ℕ × ℕ)}
    (proof : ∀ b c d : ℕ, (b,c,d) ∈ T → WideCore b c d) : TableClear T := by
  induction T with
  | nil => exact True.intro
  | cons r rs ih =>
    obtain ⟨b,c,d⟩ := r
    rw [TableClear]
    exact ⟨proof b c d List.mem_cons_self,
      ih (fun x y z hz => proof x y z (List.mem_cons_of_mem _ hz))⟩

theorem TableClear.append {T U : List (ℕ × ℕ × ℕ)}
    (left : TableClear T) (right : TableClear U) : TableClear (T ++ U) := by
  induction T with
  | nil => exact right
  | cons r rs ih =>
    rw [TableClear] at left
    rw [List.cons_append,TableClear]
    exact ⟨left.1,ih left.2⟩

theorem TableClear.packed {T : List (ℕ × ℕ × ℕ)} (all : TableClear T) :
    PackedOK (tableBits T) := by
  induction T with
  | nil => exact PackedOK.empty
  | cons r rs ih =>
    rw [TableClear] at all
    rw [tableBits]
    exact (wide_packed all.1).merge (ih all.2)

open RudinWindow in
theorem PackedOK.allowed_turn {G K N q a A : ℕ} {rev : Bool} {j : Fin K}
    {ix : Fin 11 → Fin K} {s : Fin 11 → ℕ}
    (valid : PackedOK G) (r : Row K N q a) (few : K ≤ 21) (power : q < 2^3200)
    (link : TurnLink r rev j ix A s) : allowed G (fun x => x ∈ Set.range s) := by
  intro u v x y hu hv hx hy uv vx xy cap
  cases bit : (row G (v-u) (x-u)).testBit (109-(y-u)) with
  | false => rfl
  | true =>
    unfold row at bit
    rw [Nat.testBit_mod_two_pow,Bool.and_eq_true,Nat.testBit_shiftRight] at bit
    have bad := valid (v-u) (x-u) (y-u) (by omega) (by omega) (by omega) (by omega) bit.2
    exact False.elim (wide_turn_excludes r few power link hu hv hx hy uv vx xy bad)

end RudinSmall.Dual
