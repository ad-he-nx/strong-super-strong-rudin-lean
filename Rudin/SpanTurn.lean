/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.SpanResult
public import Pivot.SmallWideDFS

@[expose] public section


/-!
The two orientations and the numerical saving are from Evan Sinclair
Smith, Pivot.SmallElevenTurn. Here the last allowed mark is included.
The proved spacing for every block of at most thirteen hits supplies
the strict inequalities at short tails, also in an equality case.
-/
namespace Rudin.Span.Turn
open Finset
variable {n : ℕ} {a q : ℤ} {v : ℕ → ℕ}

theorem savings : ∀ i : Fin 21, 13 ≤ i.val → pos i.val + 64 ≤ 11*i.val ∧
      (i.val ≠ 19 → pos i.val + 65 ≤ 11*i.val) := by
  decide +kernel
theorem tails : ∀ i : Fin 10, 11*i.val < spacing 13 i.val + 64 := by
  decide +kernel

structure Packet (n : ℕ) (v : ℕ → ℕ) (s : Fin 11 → ℕ) : Prop where
  mono : StrictMono s
  zero : s 0 = 0
  profile : ((∀ i : Fin 11, 0 < i.val → 0 < s i ∧ s i ≤ 11*i.val-1) ∧
     (∃ i : Fin 11, 4 ≤ i.val ∧ s i+33 ≤ 11*i.val)) ∨
     ((∀ i : Fin 11, s i ≤ 11*i.val) ∧ s 9 = 67 ∧ s 10 = 78)
  side : (∃ t, ∀ i, ∃ l ≤ n, v l = t+s i) ∨ (∃ t, ∀ i, ∃ l ≤ n, v l+s i = t)

theorem extreme (w : ℕ → ℤ) (n : ℕ) :
    ∃ j ≤ n, (∀ i, i ≤ n → w i ≤ w j) ∧ ∀ i, j < i → i ≤ n → w i < w j := by
  let S := range (n+1)
  have hz : 0 ∈ S := mem_range.mpr (by omega)
  obtain ⟨y,hy,top⟩ := exists_max_image S w ⟨0,hz⟩
  let T := S.filter (fun i => w i = w y)
  have ht : T.Nonempty := ⟨y,mem_filter.mpr ⟨hy,rfl⟩⟩
  let j := T.max' ht
  obtain ⟨hj,eq⟩ := mem_filter.mp (T.max'_mem ht)
  refine ⟨j,Nat.le_of_lt_succ (mem_range.mp hj),fun i hi => (top i (mem_range.mpr (by omega))).trans_eq eq.symm,?_⟩
  intro i hi le
  have mi : i ∈ S := mem_range.mpr (by omega)
  rw [show w j = w y from eq]
  exact lt_of_le_of_ne (top i mi) fun tie => hi.not_ge (T.le_max' i (mem_filter.mpr ⟨mi,tie⟩))

theorem trough (w : ℕ → ℤ) (n : ℕ) :
    ∃ j ≤ n, w j ≤ w n ∧ ∀ i, i < j → w j < w i := by
  let S := range (n+1)
  have hz : n ∈ S := mem_range.mpr (by omega)
  obtain ⟨y,hy,bot⟩ := exists_min_image S w ⟨n,hz⟩
  let T := S.filter (fun i => w i = w y)
  have ht : T.Nonempty := ⟨y,mem_filter.mpr ⟨hy,rfl⟩⟩
  let j := T.min' ht
  obtain ⟨hj,eq⟩ := mem_filter.mp (T.min'_mem ht)
  have jn : j ≤ n := Nat.le_of_lt_succ (mem_range.mp hj)
  refine ⟨j,jn,eq.trans_le (bot _ hz),?_⟩
  intro i hi
  have mi : i ∈ S := mem_range.mpr (by omega)
  rw [show w j = w y from eq]
  exact lt_of_le_of_ne (bot i mi) fun tie => hi.not_ge (T.min'_le i (mem_filter.mpr ⟨mi,tie.symm⟩))

set_option maxHeartbeats 1200000 in
theorem choose (r : Rival n q a v) (lo : 13 ≤ n) (hi : n ≤ 20) :
    ∃ s, Packet n v s := by
  let w (i : ℕ) := (v i:ℤ)-11*(i:ℤ)
  have cap : pos n + 64 ≤ 11*n ∧ (n ≠ 19 → pos n + 65 ≤ 11*n) := savings ⟨n,by omega⟩ lo
  have short := r.short
  have endsave : v n + 64 ≤ 11*n := by omega
  obtain ⟨j,hj,top,peak⟩ := extreme w n
  obtain ⟨k,hk,h1,low⟩ := trough w n
  unfold w at top h1 peak low
  have h0 := top 0 (Nat.zero_le _)
  have start := r.start
  have left : j+10 ≤ n := by
    by_contra! h
    have d := segment r initial13 j (n-j) (by omega)
    rw [Nat.add_sub_of_le hj] at d
    have t : 11*(n-j) < spacing 13 (n-j)+64 := tails ⟨n-j,by omega⟩
    omega
  have right : 10 ≤ k := by
    by_contra! h
    have d := segment r initial13 0 k (by omega)
    rw [zero_add,start,zero_add] at d
    have t : 11*k < spacing 13 k+64 := tails ⟨k,by omega⟩
    omega
  have front (m : ℕ) (jm : j ≤ m) (mj : m ≤ j+10) (mn : m ≤ n)
      (side : v m + 33 + 11*j ≤ v j + 11*m) : ∃ s, Packet n v s := by
    let s (i : Fin 11) := v (j+i.val)-v j
    have off (i : Fin 11) : v (j+i.val) = v j + s i :=
      (Nat.add_sub_of_le (r.le (by omega : j ≤ j+i.val) (by omega))).symm
    refine ⟨s,⟨?_,by simp [s],Or.inl ⟨?_,?_⟩,Or.inl ⟨v j,fun i => ⟨j+i.val,by omega,off i⟩⟩⟩⟩
    · intro i l il
      have := r.rise (j+i.val) (j+l.val) (by omega) (by omega)
      have := off i
      have := off l
      omega
    · intro i pi
      have := r.rise j (j+i.val) (by omega) (by omega)
      have := peak (j+i.val) (by omega) (by omega)
      have := off i
      omega
    · let i : Fin 11 := ⟨m-j,by omega⟩
      have eq : j+i.val = m := Nat.add_sub_of_le (by omega)
      have off' := off i
      rw [eq] at off'
      have jlt : j < m := lt_of_le_of_ne jm (by intro h;have := congrArg v h;omega)
      have inc := r.rise j m jlt mn
      exact ⟨i,by omega,by omega⟩
  have back (m : ℕ) (mk : m ≤ k) (km : k ≤ m+10)
      (side : v k + 33 + 11*m ≤ v m + 11*k) : ∃ s, Packet n v s := by
    let s (i : Fin 11) := v k-v (k-i.val)
    have off (i : Fin 11) : v (k-i.val) + s i = v k :=
      Nat.add_sub_of_le (r.le (Nat.sub_le _ _) hk)
    refine ⟨s,⟨?_,by simp [s],Or.inl ⟨?_,?_⟩,Or.inr ⟨v k,fun i => ⟨k-i.val,by omega,off i⟩⟩⟩⟩
    · intro i l il
      have := r.rise (k-l.val) (k-i.val) (by omega) (by omega)
      have := off i
      have := off l
      omega
    · intro i pi
      have := r.rise (k-i.val) k (by omega) hk
      have := low (k-i.val) (by omega)
      have := off i
      omega
    · let i : Fin 11 := ⟨k-m,by omega⟩
      have iv : i.val = k-m := rfl
      have eq : k-i.val = m := by omega
      have off' := off i
      rw [eq] at off'
      have mlt : m < k := lt_of_le_of_ne mk (by intro h;have := congrArg v h;omega)
      have inc := r.rise m k mlt hk
      exact ⟨i,by omega,by omega⟩

  by_cases f : v 10 + 33 + 11*j ≤ v j + 11*10
  · exact front 10 (by omega) (by omega) (by omega) f
  by_cases b : v k + 33 + 11*10 ≤ v 10 + 11*k
  · exact back 10 (by omega) (by omega) b
  have ns : n = 19 := by by_contra ht; have := cap.2 ht; omega
  by_cases f' : v 9 + 33 + 11*j ≤ v j + 11*9
  · exact front 9 (by omega) (by omega) (by omega) f'
  by_cases b' : v k + 33 + 11*9 ≤ v 9 + 11*k
  · exact back 9 (by omega) (by omega) b'
  refine ⟨fun i => v i.val,⟨?_,start,Or.inr ⟨?_,?_,?_⟩,Or.inl ⟨0,?_⟩⟩⟩
  · intro l m lm
    exact r.rise l.val m.val lm (by omega)
  · intro i
    have := top i.val (by omega)
    omega
  · change v 9 = 67
    omega
  · change v 10 = 78
    omega
  · intro i
    exact ⟨i.val,by omega,(zero_add _).symm⟩

end Rudin.Span.Turn
