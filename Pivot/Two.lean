module

public import Pivot.Odd

@[expose] public section
set_option autoImplicit false

noncomputable section
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Beal.Cyclic.Fiber
open Real
open scoped Classical
namespace RudinPivot


namespace Data
variable {q L : ℕ} {D : Data q L} {p : Nat.Primes} {d : Idx → Ext p}

def lambda (L : ℕ) := log (L:ℝ) / log 2

lemma log2pos : 0 < log 2 := log_pos (by norm_num)

lemma ordBound {n : ℕ} (hn : n ≠ 0) (h : n ≤ L) : ordN 2 n ≤ lambda L := by
  have div : 2 ^ n.factorization 2 ∣ n := by
    rw [Nat.factorization_def _ Nat.prime_two]
    exact pow_padicValNat_dvd
  have le := (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) div).trans h
  have u := log_le_log (by positivity : (0:ℝ) < 2 ^ n.factorization 2)
    (show (2:ℝ) ^ n.factorization 2 ≤ L by exact_mod_cast le)
  rw [log_pow] at u
  exact (le_div_iff₀ log2pos).mpr u

lemma eBound (D : Data q L) (hp : p.val = 2) : 2 * D.e p ≤ lambda L := by
  rw [lambda,le_div_iff₀ log2pos,e,ordN,hp]
  exact D.parity

lemma Roots.dyadEdge (hd : D.Roots d) (hp : p.val = 2) {i j : Idx} (ij : i ≠ j) :
    D.ev d i j ≤ 2 * lambda L := by
  have g : D.gap p i j ≤ lambda L := by
    rw [gap,ordZ,hp]
    exact ordBound (Int.natAbs_ne_zero.mpr (D.sep_ne ij)) (D.sep j i)
  linarith only [hd.prodVal ij,hd.mv0 ij,D.eBound hp,g]

lemma Roots.dyadWidth (hd : D.Roots d) (hp : p.val = 2) : D.w d ≤ 4 * lambda L := by
  have a : 0 ≤ padVal (D.u d) := by
    rw [hd.uv]; exact add_nonneg (hd.ev0 (by decide)) (hd.ev0 (by decide))
  have b : 0 ≤ padVal (D.v d) := by
    rw [hd.vv]; exact add_nonneg (hd.ev0 (by decide)) (hd.ev0 (by decide))
  have c : 0 ≤ padVal (D.t d) := by
    rw [hd.tv]; exact add_nonneg (hd.ev0 (by decide)) (hd.ev0 (by decide))
  have u : padVal (D.u d) ≤ 4 * lambda L := by
    rw [hd.uv,show 4 * lambda L = 2 * lambda L + 2 * lambda L by ring]
    exact add_le_add (hd.dyadEdge hp (by decide)) (hd.dyadEdge hp (by decide))
  have v : padVal (D.v d) ≤ 4 * lambda L := by
    rw [hd.vv,show 4 * lambda L = 2 * lambda L + 2 * lambda L by ring]
    exact add_le_add (hd.dyadEdge hp (by decide)) (hd.dyadEdge hp (by decide))
  have t : padVal (D.t d) ≤ 4 * lambda L := by
    rw [hd.tv,show 4 * lambda L = 2 * lambda L + 2 * lambda L by ring]
    exact add_le_add (hd.dyadEdge hp (by decide)) (hd.dyadEdge hp (by decide))
  unfold w
  rcases triSplit hd.u_ne hd.v_ne hd.t_ne (D.sum d) with ⟨_,e⟩|⟨e,_⟩
  · rw [← e]
    exact (sub_le_self _ (le_min a (le_min b c))).trans t
  rw [← e]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

def penalty (L : ℕ) := 4 + (2/3 + 0.011595) * lambda L

def gain (D : Data q L) (p : Nat.Primes) :=
  D.Bterm p - if p.val = 2 then penalty L else 0

lemma Roots.dyad (hd : D.Roots d) (hp : p.val = 2) :
    D.Score d (D.gain p) := by
  obtain ⟨u,v,t⟩ := hd.loss (show 1+2*dy p.val = 3 by norm_num [dy,hp])
  apply (seenTwo hp u v t).mono
  rw [gain,ite_eq_left hp,penalty,Bterm]
  have le := hd.dyadWidth hp
  unfold w at le
  linarith only [D.Rnn p,D.Gnn p,D.eBound hp,le]

lemma Roots.earn (hd : D.Roots d) : D.Earn d (D.gain p) := by
  by_cases hp : p.val = 2
  · exact Earn.const (fun s => (hd.flipped s).dyad hp)
  rw [gain,ite_eq_right hp,sub_zero]
  exact hd.odd hp

lemma Roots.localGain {d : Idx → Qbar} (hd : D.Roots d)
    (p : Nat.Primes) (σ : Qbar →+* Ext p) :
    ∃ f : Sign → ℝ, (∀ s, At p σ (D.row (flip d s)) (f s)) ∧ 16*D.gain p ≤ ∑ s, f s := by
  obtain ⟨f,h,g⟩ := (hd.map σ).earn
  refine ⟨f,?_,g⟩
  intro s
  simp only [At,row,mapU,mapV,mapT,sign_map]
  exact h s

end Data
end RudinPivot
