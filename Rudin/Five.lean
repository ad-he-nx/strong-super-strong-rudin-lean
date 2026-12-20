/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Spacing

@[expose] public section


/-! Selection from Section 4 with an elementary choice of the number of
doublings. The argument has no finite arithmetical subcases to enumerate. -/
namespace Rudin

def width (m : ℕ) := if m < 314 then 2*m+40 else (7*m+3)/4

theorem width_le {m : ℕ} (hm : 145 ≤ m) : width m ≤ 3*m := by unfold width; split <;> omega

/-- All five positions have index at least their span. -/
def Cluster (n D : ℕ) (v : ℕ → ℕ) (i : ℕ) : Prop :=
  i+4 ≤ n ∧ v (i+4) ≤ v i + D ∧ v (i+4) ≤ v i + v i

private theorem doubling (k : ℕ) (hk : 10 ≤ k) : 64*k ≤ 2^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k h ih => rw [pow_succ]; omega

private theorem width_budget (m : ℕ) (hm : 145 ≤ m) :
    ∃ k, width m ≤ 2^k ∧ 4*k+1 < m ∧ 3*m^2 < 2*(m-(4*k+1))*width m := by
  unfold width
  split
  next h =>
    refine ⟨10, by omega, by omega, ?_⟩
    change 3*m^2 < 2*(m-41)*(2*m+40)
    have h1 : m - 41 + 41 = m := by omega
    nlinarith [Nat.mul_le_mul_right m h1.le,Nat.mul_le_mul_right m h1.ge,
      Nat.mul_le_mul_right m hm]
  next h =>
    let k := m/32+1
    have hu : 10 ≤ k := by unfold k; omega
    have hl : 32*k ≤ m+32 := by unfold k; omega
    have hb : (7*m+3)/4 ≤ 64*k := by unfold k; omega
    refine ⟨k, hb.trans (doubling k hu), by omega, ?_⟩
    have h1 : 7*m ≤ 4*((7*m+3)/4) := by omega
    have h2 : 7*m-40 ≤ 8*(m-(4*k+1)) := by omega
    have h3 : 7*m-40+40=7*m := by omega
    nlinarith only [Nat.mul_le_mul h2 h1,congrArg (fun z => z*m) h3,
      Nat.mul_le_mul_right m (show 314 ≤ m by omega),show 0<m by omega]

theorem five_positions {n : ℕ} {v : ℕ → ℕ} (hm : 144 ≤ n)
    (hs : ∀ i j, i < j → j ≤ n → v i < v j) (hv : v n ≤ pos n) :
    ∃ i, Cluster n (width (n+1)) v i := by
  let D := width (n+1)
  obtain ⟨k,hk,hkn,hb⟩ := width_budget (n+1) (by omega)
  change D ≤ 2^k at hk
  by_contra! h
  have grow (i : ℕ) (hi : i+4 ≤ n) : v i + min D (v i) < v (i+4) := by
    have hf := h i
    change ¬Cluster n D v i at hf
    unfold Cluster at hf
    omega
  have init (j : ℕ) (hj : 4*j+1 ≤ n) : min D (2^j) ≤ v (4*j+1) := by
    induction j with
    | zero => have := hs 0 1 (by omega) (by omega); change min D 1 ≤ v 1; omega
    | succ j ih =>
      have hi := ih (by omega)
      have hh := grow (4*j+1) (by omega)
      rw [show 4*j+1+4 = 4*(j+1)+1 by omega] at hh
      rw [pow_succ]
      omega
  let i := 4*k+1
  have hi : i ≤ n := by unfold i; omega
  have hstart : D ≤ v i := by simpa only [min_eq_left hk] using init k hi
  have run (j : ℕ) (hj : i+4*j ≤ n) : (j+1)*D ≤ v (i+4*j) := by
    induction j with
    | zero => simpa using hstart
    | succ j ih =>
      have ha := ih (by omega)
      have hu := grow (i+4*j) (by omega)
      have he : D ≤ (j+1)*D := Nat.le_mul_of_pos_left _ (by omega)
      rw [min_eq_left (he.trans ha), show i+4*j+4=i+4*(j+1) by omega] at hu
      rw [Nat.succ_mul]
      omega
  let j := (n-i)/4
  have hend : i+4*j ≤ n := by unfold j; omega
  have hle : v (i+4*j) ≤ v n := by
    rcases hend.eq_or_lt with he|hl
    · rw [he]
    · exact (hs _ _ hl le_rfl).le
  have hhit := ((run j hend).trans hle).trans hv
  have hun : n+1-(4*k+1) ≤ 4*(j+1) := by unfold j i; omega
  have hc := Nat.mul_le_mul_right D hun
  change 3*(n+1)^2 < 2*(n+1-(4*k+1))*D at hb
  nlinarith only [hc,hhit,hb,pos_bound n]

theorem Rival.five {n : ℕ} {q a : ℤ} {v : ℕ → ℕ} (r : Rival n q a v) (hn : 144 ≤ n) :
    width (n+1)^2 < q.natAbs ∧ ∃ i, Cluster n (width (n+1)) v i :=
  ⟨(Nat.pow_le_pow_left (width_le (by omega : 145 ≤ n+1)) 2).trans_lt (r.big_step hn),
    five_positions hn r.rise r.short⟩

end Rudin
