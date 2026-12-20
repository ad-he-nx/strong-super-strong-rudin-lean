module

public import Pivot.SmallEmbedTransfer

@[expose] public section

/-!
Algebraic interpretation of the kernel's packed quartets. A collection
of cleared shapes certifies the OR of the packed bits. No inverse
normalizer, distinctness hypothesis or counting assumption is needed.
-/
set_option autoImplicit false
namespace RudinSmall

def bitAddress (B C D : ℕ) : ℕ := offset B C + (50-D)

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

/-- Full rows have stride 51. Valid triangular row indices do not alias. -/
theorem bitAddress_unique {B C D b c d : ℕ}
    (B0 : 0 < B) (BC : B < C) (D50 : D ≤ 50)
    (b0 : 0 < b) (bc : b < c) (d50 : d ≤ 50)
    (eqn : bitAddress B C D = bitAddress b c d) : B = b ∧ C = c ∧ D = d := by
  change 51*slot B C + (50-D) = 51*slot b c + (50-d) at eqn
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
  ∀ B C D : ℕ, 0 < B → B < C → C < D → D ≤ 50 →
    G.testBit (bitAddress B C D) = true → Cleared B C D

theorem PackedOK.complete {G : ℕ} (ok : PackedOK G) : MaskComplete G := by
  intro B C D B0 BC CD cap bit
  change ((G >>> offset B C) % 2^51).testBit (50-D) = true at bit
  rw [Nat.testBit_mod_two_pow,Bool.and_eq_true,Nat.testBit_shiftRight] at bit
  exact ok B C D B0 BC CD cap bit.2

theorem PackedOK.quartets {G : ℕ} (ok : PackedOK G) : Quartets G :=
  quartets_of_complete ok.complete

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

theorem markBit_ok {B C D : ℕ} (B0 : 0 < B) (BC : B < C) (D50 : D ≤ 50)
    (proof : Cleared B C D) : PackedOK (markBit B C D) := by
  intro b c d b0 bc _ d50 bit
  rw [markBit,Nat.testBit_shiftLeft,Nat.testBit_two_pow_sub_one,Bool.and_eq_true,
    decide_eq_true_eq,decide_eq_true_eq] at bit
  have eqn : bitAddress B C D = bitAddress b c d := by omega
  obtain ⟨rfl,rfl,rfl⟩ := bitAddress_unique B0 BC D50 b0 bc d50 eqn
  exact proof

def orientedBits (b c d h : ℕ) : ℕ :=
  markBit (h*b) (h*c) (h*d) ||| markBit (h*d-h*c) (h*d-h*b) (h*d)

theorem orientedBits_ok {b c d h : ℕ} (b0 : 0 < b) (bc : b < c)
    (cd : c < d) (h0 : 0 < h) (cap : h*d ≤ 50) (proof : Excluded b c d h) :
    PackedOK (orientedBits b c d h) := by
  have x := Nat.mul_pos h0 b0
  have y := Nat.mul_lt_mul_of_pos_left bc h0
  have z := Nat.mul_lt_mul_of_pos_left cd h0
  unfold orientedBits
  apply PackedOK.merge
  · apply markBit_ok x y cap
    exact ⟨b,c,d,h,b0,bc,cd,h0,proof,rfl,Or.inl ⟨rfl,rfl⟩⟩
  · apply markBit_ok (B:=h*d-h*c) (C:=h*d-h*b) (by omega) (by omega) cap
    exact ⟨b,c,d,h,b0,bc,cd,h0,proof,rfl,Or.inr ⟨by omega,by omega⟩⟩

/-- Arithmetic obligation for one primitive, covering all permitted
dilations. Positivity and ordering are the only shape constraints used. -/
def CoreClear (b c d : ℕ) : Prop :=
  0 < b ∧ b < c ∧ c < d ∧ ∀ h : ℕ, 0 < h → h*d ≤ 50 → Excluded b c d h

def dilationBits (b c d : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => orientedBits b c d (k+1) ||| dilationBits b c d k

theorem CoreClear.dilations {b c d : ℕ} (core : CoreClear b c d)
    (k : ℕ) (cap : k*d ≤ 50) : PackedOK (dilationBits b c d k) := by
  obtain ⟨b0,bc,cd,proof⟩ := core
  induction k with
  | zero => exact PackedOK.empty
  | succ k ih =>
    rw [dilationBits]
    exact (orientedBits_ok b0 bc cd (Nat.succ_pos k) cap (proof _ (Nat.succ_pos k) cap)).merge
      (ih ((Nat.mul_le_mul_right d (Nat.le_succ k)).trans cap))

def coreBits (b c d : ℕ) : ℕ := dilationBits b c d (50/d)

theorem CoreClear.packed {b c d : ℕ} (core : CoreClear b c d) :
    PackedOK (coreBits b c d) := core.dilations _ (Nat.div_mul_le_self 50 d)

def tableBits : List (ℕ × ℕ × ℕ) → ℕ
  | [] => 0
  | r::rs => coreBits r.1 r.2.1 r.2.2 ||| tableBits rs

def TableClear : List (ℕ × ℕ × ℕ) → Prop
  | [] => True
  | r::rs => CoreClear r.1 r.2.1 r.2.2 ∧ TableClear rs

theorem table_of_cores {T : List (ℕ × ℕ × ℕ)}
    (proof : ∀ b c d : ℕ, (b,c,d) ∈ T → CoreClear b c d) : TableClear T := by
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
    exact all.1.packed.merge (ih all.2)

theorem quartets_of_table {G : ℕ} {T : List (ℕ × ℕ × ℕ)}
    (all : TableClear T) (same : G = tableBits T) : Quartets G := by
  rw [same]
  exact all.packed.quartets

theorem quartets_of_subtable {G : ℕ} {T : List (ℕ × ℕ × ℕ)}
    (all : TableClear T) (subset : G ||| tableBits T = tableBits T) : Quartets G :=
  (all.packed.restrict subset).quartets

end RudinSmall
