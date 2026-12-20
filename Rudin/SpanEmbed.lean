/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.SpanResult
public import Rudin.Plus.Pack

@[expose] public section


/-!
Insert a signed, dilated quartet into the entire increasing list
of hits. The translation and reflection follow Evan Sinclair Smith's
Pivot.SmallWideTurnEmbedCore, now including the last possible hit.
-/
namespace Rudin.Span.Turn
open RudinSmall.Plus
variable {n : ℕ} {a q : ℤ} {v : ℕ → ℕ}

theorem four_gaps (r : Rival n q a v) {i j : ℕ} (h : i+4 ≤ j) (hn : j ≤ n) :
    v i + 8 ≤ v j := by
  have t := segment r initial13 i 4 (h.trans hn)
  rw [show spacing 13 4 = 8 by decide] at t
  exact t.trans (r.le h hn)

theorem ambient (r : Rival n q a v) (lo : 13 ≤ n) (hi : n ≤ 20)
    {u d : ℕ} (within : u+d ≤ pos n) :
    WideDense d (n+1) (fun i => (v i.val:ℤ)-u) ∧
    WideDense d (n+1) (fun i => (u:ℤ)+d-v i.rev.val) := by
  have endAt : RudinWindow.t (n+1) = pos n := rfl
  have bound (i : Fin (n+1)) : v i.val ≤ pos n := (r.le (by omega) le_rfl).trans r.short
  constructor
  · refine ⟨by omega,by omega,?_,?_,⟨-(u:ℤ),by omega,by omega,?_⟩⟩
    · intro i j ij
      have := r.rise i.val j.val ij (by omega)
      try dsimp only
      omega
    · intro i j ij
      have := four_gaps r ij (by omega)
      try dsimp only
      omega
    · intro i
      have := bound i
      try dsimp only
      omega
  · refine ⟨by omega,by omega,?_,?_,⟨(u:ℤ)+d-pos n,by omega,by omega,?_⟩⟩
    · intro i j ij
      have := r.rise j.rev.val i.rev.val (Fin.rev_lt_rev.mpr ij) (by omega)
      try dsimp only
      omega
    · intro i j ij
      have rev : j.rev.val + 4 ≤ i.rev.val := by simp only [Fin.val_rev]; omega
      have := four_gaps r rev (by omega)
      try dsimp only
      omega
    · intro i
      have := bound i.rev
      try dsimp only
      omega

theorem delta {u v b h : ℕ} (le : u ≤ v) (e : v-u = h*b) :
    (v:ℤ)-u=(h:ℤ)*b := by
  rw [←Nat.cast_sub le,e,Nat.cast_mul]

set_option exponentiation.threshold 3300 in
set_option maxHeartbeats 1500000 in
theorem quartet (r : Rival n q a v) (lo : 13 ≤ n) (hi : n ≤ 20)
    (i j k l : ℕ) (hin : i ≤ n) (hjn : j ≤ n) (hkn : k ≤ n) (hln : l ≤ n)
    (uv : v i < v j) (vx : v j < v k) (xy : v k < v l)
    (dia : v l-v i ≤ 109)
    (bad : WideTurnForbidden (v j-v i) (v k-v i) (v l-v i)) : False := by
  obtain ⟨b,c,d,h,b0,bc,cd,d50,h0,dd,order,out⟩ := bad
  have cap : h*d ≤ 109 := by rw [← dd]; exact dia
  have last : v l ≤ pos n := (r.le hln le_rfl).trans r.short
  obtain ⟨front,back⟩ := ambient r lo hi (u:=v i) (d:=h*d) (by omega)
  have hq : 0 < q := by have := r.step; omega
  have small : |q| < 2^3200 := by
    have hu := (obstruction r).2 (by omega)
    have bound : q.natAbs < 2^3200 := hu.trans_lt (by decide +kernel)
    rw [← Int.natCast_natAbs]
    exact_mod_cast bound
  obtain ⟨x,hx,_⟩ := r.roots hq
  have hp (s : Fin (n+1)) : (0:ℤ) < x s.val := by
    have ha := r.positive
    have tab := hx s.val (by omega)
    have pos : 0 < (x s.val:ℤ)^2 := by rw [tab]; positivity
    by_contra! hh
    rw [show (x s.val:ℤ) = 0 by omega] at pos
    norm_num at pos
  rcases order with ⟨db,dc⟩ | ⟨db,dc⟩
  · refine wide_turn_signed (A:=q*v i+a) (Q:=q) b0 bc cd d50 h0 cap out
      hq.ne' small _ front ?_ ?_ ?_ ?_ ?_
    · intro s
      refine ⟨x s.val,hp s,?_⟩
      rw [hx s.val (by omega)]
      ring
    · exact ⟨⟨i,by omega⟩,sub_self _⟩
    · exact ⟨⟨j,by omega⟩,delta uv.le db⟩
    · exact ⟨⟨k,by omega⟩,delta (uv.trans vx).le dc⟩
    · exact ⟨⟨l,by omega⟩,delta ((uv.trans vx).trans xy).le dd⟩
  · have eq : (v i:ℤ)+(↑(h*d):ℤ) = v l := by omega
    have rb : v l-v k = h*b := by omega
    have rc : v l-v j = h*c := by omega
    refine wide_turn_signed (A:=q*v l+a) (Q:=-q) b0 bc cd d50 h0 cap out
      (neg_ne_zero.mpr hq.ne') (by rw [abs_neg]; exact small) _ back ?_ ?_ ?_ ?_ ?_
    · intro s
      refine ⟨x s.rev.val,hp s.rev,?_⟩
      rw [hx s.rev.val (by omega),eq]
      ring
    · exact ⟨(⟨l,by omega⟩:Fin (n+1)).rev,by rw [Fin.rev_rev,eq];exact sub_self _⟩
    · exact ⟨(⟨k,by omega⟩:Fin (n+1)).rev,by rw [Fin.rev_rev,eq];exact delta xy.le rb⟩
    · exact ⟨(⟨j,by omega⟩:Fin (n+1)).rev,by rw [Fin.rev_rev,eq];exact delta (vx.trans xy).le rc⟩
    · exact ⟨(⟨i,by omega⟩:Fin (n+1)).rev,by rw [Fin.rev_rev,eq];exact delta ((uv.trans vx).trans xy).le dd⟩

end Rudin.Span.Turn
