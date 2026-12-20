/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Search
public import Rudin.Targets

@[expose] public section


/-! The six finite ranges, including all endpoint, sparse-block and slack
comparisons. The depth parameter K is the largest allowed length. -/
namespace Rudin
open Band RudinABC

inductive Zone where
  | short | medium | w214 | w226 | w244 | w265
  deriving DecidableEq, Repr

def Zone.band : Zone → Band
  | .short  => ⟨8,600,60,424,41⟩
  | .medium => ⟨5,1279,83,680,48⟩
  | .w214   => ⟨5,1279,87,610,56⟩
  | .w226   => ⟨5,1279,94,710,56⟩
  | .w244   => ⟨5,1279,102,720,56⟩
  | .w265   => ⟨5,1279,121,790,56⟩

def Zone.slack : Zone → ℕ
  | .short => 10 | .medium => 9 | .w214 => 6
  | .w226 => 16 | .w244 => 36 | .w265 => 380

def zone (n : ℕ) : Zone :=
  if n < 152 then .short else if n < 213 then .medium else
  if n < 225 then .w214 else if n < 243 then .w226 else
  if n < 264 then .w244 else .w265

theorem Zone.valid (z : Zone) : z.band.Valid := by cases z <;> decide

theorem Zone.slack_pos (z : Zone) : 0 < z.slack := by cases z <;> decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem margins : ∀ i : Fin 313, 12 ≤ i.val →
    pos i.val + (zone i.val).band.B + (zone i.val).slack ≤ (zone i.val).band.R*i.val := by
  decide +kernel

theorem margin {n : ℕ} (hl : 12 ≤ n) (hu : n < 313) :
    pos n + (zone n).band.B < (zone n).band.R*n := by
  have hh : pos n + (zone n).band.B + (zone n).slack ≤ (zone n).band.R*n :=
    margins ⟨n,hu⟩ hl
  have := (zone n).slack_pos
  omega

/-- All shapes in the certificate use *offsets* in increasing order.
The final slot in both tests is the candidate just appended. -/
structure Rules where
  four : ℕ → ℕ → ℕ → Bool
  five : ℕ → ℕ → ℕ → ℕ → Bool

def Rules.accept (t : Rules) (s : List ℕ) (y : ℕ) : Bool :=
  (s.all fun a => s.all fun b => s.all fun c =>
    if a < b ∧ b < c ∧ c < y then t.four (b-a) (c-a) (y-a) else true) &&
  ((s.take 6).all fun a => (s.take 6).all fun b => (s.take 6).all fun c =>
    (s.take 6).all fun d =>
      if a < b ∧ b < c ∧ c < d ∧ d < y then t.five (b-a) (c-a) (d-a) (y-a) else true)

def InBlock (v : ℕ → ℕ) (l r x : ℕ) : Prop := ∃ i, l ≤ i ∧ i ≤ r ∧ x = v i - v l

/-- Local arithmetic obligations for a dense block. The test only has to
accept actual tuples and may leave other tuples undecided. -/
structure Legal (t : Rules) (v : ℕ → ℕ) (l r : ℕ) : Prop where
  four : ∀ a b c y, InBlock v l r a → InBlock v l r b → InBlock v l r c →
    InBlock v l r y → a < b → b < c → c < y → t.four (b-a) (c-a) (y-a) = true
  five : ∀ a b c d y, InBlock v l r a → InBlock v l r b → InBlock v l r c →
    InBlock v l r d → InBlock v l r y → a < b → b < c → c < d → d < y →
      t.five (b-a) (c-a) (d-a) (y-a) = true

theorem accepts_of_legal {t : Rules} {b : Band} {n : ℕ} {v : ℕ → ℕ}
    (h : ∀ l r, r ≤ n → b.Dense v l r → Legal t v l r) :
    b.Sound t.accept n v := by
  intro l r hr hd j hj
  have hs := h l r hr hd
  have hm (x : ℕ) (hx : x ∈ history v l j) : InBlock v l r x := by
    obtain ⟨i,hi,hu,he⟩ := mem_history hx
    exact ⟨i,hi,by omega,he⟩
  have ht (x : ℕ) (hx : x ∈ (history v l j).take 6) : InBlock v l r x :=
    hm x (List.mem_of_mem_take hx)
  have hy : InBlock v l r (v (l+(j+1))-v l) := ⟨_,by omega,hj,rfl⟩
  simp only [Rules.accept,Bool.and_eq_true,List.all_eq_true]
  constructor
  · intro x hx y hy' z hz
    split
    next h => exact hs.four _ _ _ _ (hm x hx) (hm y hy') (hm z hz) hy h.1 h.2.1 h.2.2
    next => rfl
  · intro x hx y hy' z hz d hd'
    split
    next h => exact hs.five _ _ _ _ _ (ht x hx) (ht y hy') (ht z hz) (ht d hd') hy h.1 h.2.1 h.2.2.1 h.2.2.2
    next => rfl

theorem finite_exclude {n : ℕ} (hl : 12 ≤ n) (hu : n < 313)
    (t : Rules) (hc : (zone n).band.check t.accept = true)
    {q a : ℤ} {v : ℕ → ℕ} (r : Rival n q a v)
    (hs : ∀ l k, k ≤ n → (zone n).band.Dense v l k → Legal t v l k) : False := by
  have hg := check_sound (zone n).valid hc (accepts_of_legal hs) r.rise
  unfold Good at hg
  rw [r.start, Nat.zero_add, Nat.mul_zero, Nat.add_zero] at hg
  have := margin hl hu
  have := r.short
  omega

end Rudin
