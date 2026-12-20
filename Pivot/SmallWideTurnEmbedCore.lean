module

public import Pivot.SmallWideSieve
public import Pivot.SmallWideRow
public import Pivot.SmallEmbed

@[expose] public section

/-!
The order here is that of the original Row. The only reflection in
this file chooses the orientation of the certified arithmetic core.
Following SmallEmbed, both orientations retain every ambient hit.
The dilation moves into the quartet step, never the ambient hit indices.
-/
set_option autoImplicit false
namespace RudinSmall
open RudinEC RudinWindow

def WideTurnForbidden (B C D : ℕ) : Prop :=
  ∃ b c d h : ℕ, 0 < b ∧ b < c ∧ c < d ∧ d ≤ 50 ∧ 0 < h ∧ D = h*d ∧
    ((B = h*b ∧ C = h*c) ∨ (D-C = h*b ∧ D-B = h*c)) ∧ WideExcluded b c d h

theorem WideTurnForbidden.flip {B C D : ℕ} (bad : WideTurnForbidden B C D)
    (bd : B ≤ D) (cd : C ≤ D) : WideTurnForbidden (D-C) (D-B) D := by
  obtain ⟨b,c,d,h,b0,bc,lt,cap,h0,eq,order,out⟩ := bad
  refine ⟨b,c,d,h,b0,bc,lt,cap,h0,eq,?_,out⟩
  rcases order with ⟨eb,ec⟩ | ⟨eb,ec⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inl ⟨eb,ec⟩

private theorem scaled_step {h : ℕ} {Q : ℤ} (h0 : 0 < h) (cap : h ≤ 109)
    (small : |Q| < 2^3200) : |(h:ℤ)*Q| < 2^3207 := by
  have pos : 0 < (h:ℤ) := by exact_mod_cast h0
  have high : (h:ℤ) ≤ 2^7 := by exact_mod_cast cap.trans (by decide : 109 ≤ (2:ℕ)^7)
  rw [abs_mul, abs_of_pos pos]
  calc
    _ < (h:ℤ)*2^3200 := mul_lt_mul_of_pos_left small pos
    _ ≤ (2:ℤ)^7*2^3200 := mul_le_mul_of_nonneg_right high (by positivity)
    _ = 2^3207 := (pow_add (2:ℤ) 7 3200).symm

/-- Q is the signed ambient step. The quartet has h-coordinate 1,
signed step h*Q, and its own width is d. The ambient width is h*d. -/
theorem wide_turn_signed {K b c d h : ℕ} {A Q : ℤ}
    (b0 : 0 < b) (bc : b < c) (cd : c < d) (d50 : d ≤ 50)
    (h0 : 0 < h) (cap : h*d ≤ 109) (out : WideExcluded b c d h)
    (nz : Q ≠ 0) (small : |Q| < 2^3200)
    (n : Fin K → ℤ) (ambient : WideDense (h*d) K n)
    (hits : ∀ i, ∃ z : ℤ, 0 < z ∧ z^2 = A + n i*Q)
    (zero : ∃ i, n i = 0) (atB : ∃ i, n i = (h:ℤ)*b)
    (atC : ∃ i, n i = (h:ℤ)*c) (atD : ∃ i, n i = (h:ℤ)*d) : False := by
  obtain ⟨iz,ez⟩ := zero
  obtain ⟨ib,eb⟩ := atB
  obtain ⟨ic,ec⟩ := atC
  obtain ⟨id',ed⟩ := atD
  obtain ⟨r,r0,er⟩ := hits iz
  obtain ⟨s,s0,es⟩ := hits ib
  obtain ⟨t,t0,et⟩ := hits ic
  obtain ⟨w,w0,ew⟩ := hits id'
  rw [ez, zero_mul, add_zero] at er
  have hpos : 0 < (h:ℤ) := by exact_mod_cast h0
  have lower : h ≤ h*d := le_mul_of_one_le_right (Nat.zero_le _) (by omega)
  have power := scaled_step h0 (lower.trans cap) small
  have big : (2:ℤ)^3207 ≤ 2^6000 := by
    exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 3207 ≤ 6000))
  let F : Quad := {
    b := b
    c := c
    d := d
    h := 1
    q := (h:ℤ)*Q
    r := r
    s := s
    t := t
    w := w
    b0 := by exact_mod_cast b0
    bc := by exact_mod_cast bc
    cd := by exact_mod_cast cd
    h0 := by decide
    width := by rw [one_mul]; exact_mod_cast d50
    nz := mul_ne_zero hpos.ne' nz
    step := power.trans_le big
    r0 := r0
    s0 := s0
    t0 := t0
    w0 := w0
    rb := by rw [es,eb,er]; ring
    rc := by rw [et,ec,er]; ring
    rd := by rw [ew,ed,er]; ring
  }
  refine out F rfl rfl rfl rfl power Q rfl K n ambient ?_
  intro i
  obtain ⟨z,_,e⟩ := hits i
  change IsSquare (r^2+n i*Q)
  exact ⟨z,by rw [er,← e,pow_two]⟩

/-- No packet orientation appears here. The four original marks are
in increasing order, and the full list is reversed only for a reflected
arithmetic certificate. -/
theorem wide_original_excludes {K N q a : ℕ} (r : Row K N q a)
    (few : K ≤ 21) (power : q < 2^3200) (u v x y : Fin K)
    (uv : r.n u < r.n v) (vx : r.n v < r.n x) (xy : r.n x < r.n y)
    (dia : r.n y-r.n u ≤ 109)
    (bad : WideTurnForbidden (r.n v-r.n u) (r.n x-r.n u) (r.n y-r.n u)) : False := by
  obtain ⟨b,c,d,h,b0,bc,cd,d50,h0,dd,order,out⟩ := bad
  have cap : h*d ≤ 109 := by rw [← dd]; exact dia
  have delta : r.n u+h*d = r.n y := by omega
  obtain ⟨front,back⟩ := wide_row r few (r.bound y) delta
  have pos : 0 < (q:ℤ) := by exact_mod_cast (show 0 < q from r.good.1)
  have small : |(q:ℤ)| < 2^3200 := by rw [abs_of_pos pos]; exact_mod_cast power
  rcases order with ⟨db,dc⟩ | ⟨db,dc⟩
  · refine wide_turn_signed (A:=(q:ℤ)*r.n u+a) (Q:=(q:ℤ)) b0 bc cd d50 h0 cap out
      pos.ne' small (translated r.n (r.n u)) front ?_ ?_ ?_ ?_ ?_
    · intro i
      obtain ⟨z,z0,eq⟩ := int_root r.good.2.1 (r.hit i)
      refine ⟨z,z0,?_⟩
      rw [eq]
      unfold translated
      ring
    · exact ⟨u,by rw [translated,sub_self]⟩
    · exact ⟨v,cast_delta uv.le db⟩
    · exact ⟨x,cast_delta (uv.trans vx).le dc⟩
    · exact ⟨y,cast_delta ((uv.trans vx).trans xy).le dd⟩
  · have rb : r.n y-r.n x = h*b := by omega
    have rc : r.n y-r.n v = h*c := by omega
    refine wide_turn_signed (A:=(q:ℤ)*r.n y+a) (Q:=-(q:ℤ)) b0 bc cd d50 h0 cap out
      (neg_ne_zero.mpr pos.ne') (by rw [abs_neg]; exact small)
      (reflected r.n (r.n y)) back ?_ ?_ ?_ ?_ ?_
    · intro i
      obtain ⟨z,z0,eq⟩ := int_root r.good.2.1 (r.hit i.rev)
      refine ⟨z,z0,?_⟩
      rw [eq]
      unfold reflected
      ring
    · exact ⟨y.rev,by rw [reflected,Fin.rev_rev,sub_self]⟩
    · exact ⟨x.rev,by rw [reflected,Fin.rev_rev]; exact cast_delta xy.le rb⟩
    · exact ⟨v.rev,by rw [reflected,Fin.rev_rev]; exact cast_delta (vx.trans xy).le rc⟩
    · exact ⟨u.rev,by rw [reflected,Fin.rev_rev]; exact cast_delta ((uv.trans vx).trans xy).le dd⟩

end RudinSmall
