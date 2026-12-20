/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Sparse

@[expose] public section


/-! Pure Boolean reference checker and proof of soundness for Section 6.
The previous positions in a node are stored in reverse order. A successful
check excludes the depth and deficit events simultaneously. -/
namespace Rudin.Band
abbrev Test := List ℕ → ℕ → Bool

def history (v : ℕ → ℕ) (l : ℕ) : ℕ → List ℕ
  | 0 => [0]
  | j+1 => (v (l+(j+1)) - v l) :: history v l j

@[simp] theorem history_length (v : ℕ → ℕ) (l j : ℕ) : (history v l j).length = j+1 := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [history,List.length_cons,ih]

theorem history_head (v : ℕ → ℕ) (l j : ℕ) :
    (history v l j).headD 0 = v (l+j) - v l := by
  cases j with
  | zero => simp [history]
  | succ j => rfl

theorem mem_history {v : ℕ → ℕ} {l j z : ℕ} (h : z ∈ history v l j) :
    ∃ i, l ≤ i ∧ i ≤ l+j ∧ z = v i - v l := by
  induction j with
  | zero => simp [history] at h; exact ⟨l,le_rfl,by omega,by omega⟩
  | succ j ih =>
    rw [history,List.mem_cons] at h
    rcases h with he|h
    · exact ⟨_,by omega,le_rfl,he⟩
    · obtain ⟨i,hi,hj,he⟩ := ih h
      exact ⟨i,hi,by omega,he⟩

def search (b : Band) (ok : Test) : ℕ → List ℕ → Bool
  | 0, _ => false
  | fuel+1, s =>
    (List.range (b.R*s.length)).all fun y =>
      if s.headD 0 < y ∧ ok s y = true then
        decide (b.R*s.length ≤ y+b.B) && search b ok fuel (y::s)
      else true

def check (b : Band) (ok : Test) : Bool := b.search ok b.K [0]

/-- Every new hit in every dense block must pass the local test. Anchor
witnesses may lie outside the current prefix. -/
def Sound (b : Band) (ok : Test) (n : ℕ) (v : ℕ → ℕ) : Prop :=
  ∀ l r, r ≤ n → b.Dense v l r → ∀ j, l+(j+1) ≤ r →
    ok (history v l j) (v (l+(j+1)) - v l) = true

variable {b : Band} {ok : Test} {n l r : ℕ} {v : ℕ → ℕ}

theorem positive_fuel {d : ℕ} {s : List ℕ} (h : b.search ok d s = true) : 0 < d := by
  cases d
  · simp [search] at h
  · omega

theorem check_sound (hb : b.Valid) (hc : b.check ok = true)
    (hs : b.Sound ok n v) (hv : ∀ i j, i < j → j ≤ n → v i < v j) :
    b.Good v 0 n := by
  by_contra hn
  obtain ⟨l,r,hr,h⟩ := minimal_exists hn
  have mono (i j : ℕ) (hij : i ≤ j) (hj : j ≤ r) : v i ≤ v j := by
    rcases hij.eq_or_lt with rfl|hl
    · exact le_rfl
    · exact (hv _ _ hl (hj.trans hr)).le
  have hd := h.dense hb mono
  have walk (j : ℕ) (hj : l+j ≤ r) :
      b.Good v l (l+j) ∧ b.search ok (b.K-j) (history v l j) = true := by
    induction j with
    | zero =>
      refine ⟨?_,hc⟩
      unfold Good
      simp
    | succ j ih =>
      obtain ⟨_,ht⟩ := ih (by omega)
      have hd' := positive_fuel ht
      let S := history v l j
      let y := v (l+(j+1)) - v l
      have hy : y < b.R*S.length := by
        dsimp only [S,y]
        rw [history_length]
        have hle := mono l (l+(j+1)) (by omega) hj
        have hfast := h.fast (j+1) (by omega) hj
        omega
      have hy' : S.headD 0 < y := by
        dsimp only [S,y]
        rw [history_head]
        have := hv (l+j) (l+(j+1)) (by omega) (hj.trans hr)
        have := mono l (l+j) (by omega) (by omega)
        omega
      rw [show b.K-j = (b.K-(j+1))+1 by omega,search] at ht
      have hnext := List.all_eq_true.mp ht y (List.mem_range.mpr hy)
      change (if S.headD 0 < y ∧ ok S y = true then
        decide (b.R*S.length ≤ y+b.B) && search b ok (b.K-(j+1)) (y::S)
        else true) = true at hnext
      rw [ite_eq_left (And.intro hy' (hs l r hr hd j hj)), Bool.and_eq_true, decide_eq_true_eq] at hnext
      refine ⟨?_,hnext.2⟩
      have hz := hnext.1
      dsimp only [S,y] at hz
      rw [history_length] at hz
      have hle := mono l (l+(j+1)) (by omega) hj
      unfold Good
      rw [Nat.mul_add]
      omega
  have hle := h.le
  have he : l+(r-l) = r := by omega
  have hfinal := (walk (r-l) he.le).1
  rw [he] at hfinal
  exact h.bad hfinal

/-- Tiny regression examples exercise real branching, terminal debt and
the depth limit. The actual paper bands require separate certificates. -/
example : (Band.mk 2 5 3 2 2).check (fun s y => decide (s.length = 1 ∧ y = 1)) = true := by
  decide
example : (Band.mk 2 5 3 1 2).check (fun s y => decide (s.length = 1 ∧ y = 1)) = false := by
  decide
example : (Band.mk 2 5 3 10 2).check (fun _ _ => true) = false := by decide

end Rudin.Band
