module

public import Pivot.SmallDense

@[expose] public section

/-!
A quartet in a dense small list determines a signed Quad, with every hit
retained. The relative positions are normalized at the left or right
end of this quartet, which need not contain the first hit of the list.
-/
set_option autoImplicit false
namespace RudinSmall
open RudinWindow

/-- The specified coordinates and all the translated hit data, including
the sign of the step and the precise value at the new origin. -/
def Realized (b c d h : ℕ) {K : ℕ} (j : Fin K → ℤ) (Q A : ℤ) : Prop :=
  ∃ F : RudinEC.Quad, F.b = (b : ℤ) ∧ F.c = (c : ℤ) ∧ F.d = (d : ℤ) ∧
    F.h = (h : ℤ) ∧ F.q = Q ∧ F.r^2 = A ∧ Dense F K j

theorem Realized.contra {b c d h K : ℕ} {j : Fin K → ℤ} {Q A : ℤ}
    (data : Realized b c d h j Q A) (out : Excluded b c d h) : False := by
  obtain ⟨F,fb,fc,fd,fh,_,_,e⟩ := data
  exact out F fb fc fd fh K j e

theorem realize {b c d h K : ℕ} {j : Fin K → ℤ} {Q A : ℤ}
    (b0 : 0 < b) (bc : b < c) (cd : c < d) (h0 : 0 < h)
    (many : 5 ≤ K) (few : K ≤ 12) (nz : Q ≠ 0) (step : |Q| < 2^6000)
    (mono : StrictMono j) (span : ∀ i k, j i - j k < (t K : ℤ))
    (hits : ∀ i, ∃ x : ℤ, 0 < x ∧ x^2 = A + j i*Q)
    (zero : ∃ i, j i = 0) (atB : ∃ i, j i = (h:ℤ)*b)
    (atC : ∃ i, j i = (h:ℤ)*c) (atD : ∃ i, j i = (h:ℤ)*d) :
    Realized b c d h j Q A := by
  obtain ⟨iz,ez⟩ := zero
  obtain ⟨ib,eb⟩ := atB
  obtain ⟨ic,ec⟩ := atC
  obtain ⟨id',ed⟩ := atD
  obtain ⟨r,r0,er⟩ := hits iz
  obtain ⟨s,s0,es⟩ := hits ib
  obtain ⟨u,u0,eu⟩ := hits ic
  obtain ⟨w,w0,ew⟩ := hits id'
  rw [ez,zero_mul,add_zero] at er
  have cap : (t K : ℤ) ≤ 51 := by exact_mod_cast twelve few
  have hi (i : Fin K) : j i ≤ 50 := by
    have a := span i iz
    rw [ez] at a
    omega
  have lo (i : Fin K) : (h:ℤ)*d-50 ≤ j i := by
    have a := span id' i
    rw [ed] at a
    omega
  have width : (h:ℤ)*d ≤ 50 := by rw [← ed]; exact hi id'
  let F : RudinEC.Quad := {
    b := b
    c := c
    d := d
    h := h
    q := Q
    r := r
    s := s
    t := u
    w := w
    b0 := by exact_mod_cast b0
    bc := by exact_mod_cast bc
    cd := by exact_mod_cast cd
    h0 := by exact_mod_cast h0
    width := width
    nz := nz
    step := step
    r0 := r0
    s0 := s0
    t0 := u0
    w0 := w0
    rb := by rw [er,← eb]; exact es
    rc := by rw [er,← ec]; exact eu
    rd := by rw [er,← ed]; exact ew
  }
  refine ⟨F,rfl,rfl,rfl,rfl,rfl,er,?_⟩
  refine ⟨many,few,mono,?_,lo,hi,span,⟨iz,ez⟩,
    ⟨ib,eb⟩,⟨ic,ec⟩,⟨id',ed⟩⟩
  intro i
  obtain ⟨x,_,ex⟩ := hits i
  change IsSquare (r^2+j i*Q)
  exact ⟨x,by rw [er,← ex,pow_two]⟩

/-- Taking integer differences after casting avoids truncated subtraction,
including for hits outside the four distinguished positions. -/
def translated {K : ℕ} (n : Fin K → ℕ) (u : ℕ) (i : Fin K) : ℤ :=
  (n i:ℤ) - u

def reflected {K : ℕ} (n : Fin K → ℕ) (y : ℕ) (i : Fin K) : ℤ :=
  (y:ℤ) - n i.rev

theorem int_root {q a m : ℕ} (ap : 0 < a) (hit : IsSquare (q*m+a)) :
    ∃ x : ℤ, 0 < x ∧ x^2 = (q:ℤ)*m+a := by
  obtain ⟨r,e⟩ := IsSquare.exists_sq _ hit
  have rp : 0 < r := by
    by_contra! le
    rw [show r = 0 by omega,pow_two,zero_mul] at e
    omega
  exact ⟨r,by exact_mod_cast rp,by exact_mod_cast e.symm⟩

theorem cast_delta {u v h b : ℕ} (le : u ≤ v) (e : v-u = h*b) :
    (v:ℤ) - u = (h:ℤ)*b := by
  rw [← Nat.cast_sub le,e,Nat.cast_mul]

/-- The input marks are already in the orientation of the indicated
shape. Translate by u and keep every index in the original order. -/
theorem direct_embed {K q a u v x y b c d h : ℕ}
    (many : 5 ≤ K) (few : K ≤ 12) (qp : 0 < q) (top : q < 2^6000) (ap : 0 < a)
    (n : Fin K → ℕ) (mono : StrictMono n) (bound : ∀ i, n i < t K)
    (hit : ∀ i, IsSquare (q*n i+a))
    (hu : ∃ i, n i = u) (hv : ∃ i, n i = v) (hx : ∃ i, n i = x) (hy : ∃ i, n i = y)
    (uv : u < v) (vx : v < x) (xy : x < y)
    (b0 : 0 < b) (bc : b < c) (cd : c < d) (h0 : 0 < h)
    (db : v-u = h*b) (dc : x-u = h*c) (dd : y-u = h*d) :
    Realized b c d h (translated n u) q ((q:ℤ)*u+a) := by
  obtain ⟨iu,eu⟩ := hu
  obtain ⟨iv,ev⟩ := hv
  obtain ⟨ix,ex⟩ := hx
  obtain ⟨iy,ey⟩ := hy
  have pos : 0 < (q:ℤ) := by exact_mod_cast qp
  refine realize b0 bc cd h0 many few pos.ne' ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [abs_of_pos pos]
    exact_mod_cast top
  · intro i k lt
    have e := mono lt
    unfold translated
    omega
  · intro i k
    have e := bound i
    unfold translated
    omega
  · intro i
    obtain ⟨z,z0,eqn⟩ := int_root ap (hit i)
    refine ⟨z,z0,?_⟩
    rw [eqn]
    unfold translated
    ring
  · exact ⟨iu,by rw [translated,eu,sub_self]⟩
  · exact ⟨iv,by rw [translated,ev]; exact cast_delta uv.le db⟩
  · exact ⟨ix,by rw [translated,ex]; exact cast_delta (uv.trans vx).le dc⟩
  · exact ⟨iy,by rw [translated,ey]; exact cast_delta ((uv.trans vx).trans xy).le dd⟩

/-- Reflection sends y,x,v,u to 0,hb,hc,hd. Translate at y, reverse all
K indices to retain strict order, and use the negative step. -/
theorem reflected_embed {K q a u v x y b c d h : ℕ}
    (many : 5 ≤ K) (few : K ≤ 12) (qp : 0 < q) (top : q < 2^6000) (ap : 0 < a)
    (n : Fin K → ℕ) (mono : StrictMono n) (bound : ∀ i, n i < t K)
    (hit : ∀ i, IsSquare (q*n i+a))
    (hu : ∃ i, n i = u) (hv : ∃ i, n i = v) (hx : ∃ i, n i = x) (hy : ∃ i, n i = y)
    (uv : u < v) (vx : v < x) (xy : x < y)
    (b0 : 0 < b) (bc : b < c) (cd : c < d) (h0 : 0 < h)
    (db : y-x = h*b) (dc : y-v = h*c) (dd : y-u = h*d) :
    Realized b c d h (reflected n y) (-(q:ℤ)) ((q:ℤ)*y+a) := by
  obtain ⟨iu,eu⟩ := hu
  obtain ⟨iv,ev⟩ := hv
  obtain ⟨ix,ex⟩ := hx
  obtain ⟨iy,ey⟩ := hy
  have pos : 0 < (q:ℤ) := by exact_mod_cast qp
  refine realize b0 bc cd h0 many few (neg_ne_zero.mpr pos.ne') ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [abs_neg,abs_of_pos pos]
    exact_mod_cast top
  · intro i k lt
    have e := mono (Fin.rev_lt_rev.mpr lt)
    unfold reflected
    omega
  · intro i k
    have e := bound k.rev
    unfold reflected
    omega
  · intro i
    obtain ⟨z,z0,eqn⟩ := int_root ap (hit i.rev)
    refine ⟨z,z0,?_⟩
    rw [eqn]
    unfold reflected
    ring
  · exact ⟨iy.rev,by rw [reflected,Fin.rev_rev,ey,sub_self]⟩
  · exact ⟨ix.rev,by rw [reflected,Fin.rev_rev,ex]; exact cast_delta xy.le db⟩
  · exact ⟨iv.rev,by rw [reflected,Fin.rev_rev,ev]; exact cast_delta (vx.trans xy).le dc⟩
  · exact ⟨iu.rev,by
      rw [reflected,Fin.rev_rev,eu]
      exact cast_delta ((uv.trans vx).trans xy).le dd⟩

end RudinSmall
