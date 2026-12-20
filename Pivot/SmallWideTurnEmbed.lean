module

public import Pivot.SmallWideTurnEmbedCore
public import Pivot.SmallElevenSigned

@[expose] public section

/-!
Erase the packet orientation before invoking the arithmetic certificate.
A reflected packet reverses both interior ranks, so its new offsets
are D−C, D−B, D. Neither step removes any exterior square hits.
-/
set_option autoImplicit false
namespace RudinSmall
open RudinWindow

theorem wide_turn_diameter {K N q a A u y : ℕ} {r : Row K N q a}
    {rev : Bool} {j : Fin K} {ix : Fin 11 → Fin K} {s : Fin 11 → ℕ}
    (link : TurnLink r rev j ix A s) (hy : y ∈ Set.range s) : y-u ≤ 109 := by
  obtain ⟨i,rfl⟩ := hy
  have last : (10:Fin 11).val = 10 := rfl
  have le : i ≤ (10:Fin 11) := show i.val ≤ (10:Fin 11).val by omega
  exact (Nat.sub_le _ _).trans ((link.mono.monotone le).trans link.profile.span.2)

theorem wide_turn_excludes {K N q a A u v x y : ℕ}
    {rev : Bool} {j : Fin K} {ix : Fin 11 → Fin K} {s : Fin 11 → ℕ}
    (r : Row K N q a) (few : K ≤ 21) (power : q < 2^3200)
    (link : TurnLink r rev j ix A s)
    (hu : u ∈ Set.range s) (hv : v ∈ Set.range s)
    (hx : x ∈ Set.range s) (hy : y ∈ Set.range s)
    (uv : u < v) (vx : v < x) (xy : x < y)
    (bad : WideTurnForbidden (v-u) (x-u) (y-u)) : False := by
  have dia := wide_turn_diameter (u:=u) link hy
  obtain ⟨iu,hU⟩ := hu
  obtain ⟨iv,hV⟩ := hv
  obtain ⟨ix',hX⟩ := hx
  obtain ⟨iy,hY⟩ := hy
  have eu := link.offset iu
  have ev := link.offset iv
  have ex := link.offset ix'
  have ey := link.offset iy
  rw [hU] at eu
  rw [hV] at ev
  rw [hX] at ex
  rw [hY] at ey
  cases rev
  · change r.n j+u = r.n (ix iu) at eu
    change r.n j+v = r.n (ix iv) at ev
    change r.n j+x = r.n (ix ix') at ex
    change r.n j+y = r.n (ix iy) at ey
    have B : r.n (ix iv)-r.n (ix iu) = v-u := by omega
    have C : r.n (ix ix')-r.n (ix iu) = x-u := by omega
    have D : r.n (ix iy)-r.n (ix iu) = y-u := by omega
    refine wide_original_excludes r few power (ix iu) (ix iv) (ix ix') (ix iy)
      (by omega) (by omega) (by omega) (by omega) ?_
    rw [B,C,D]
    exact bad
  · change r.n (ix iu)+u = r.n j at eu
    change r.n (ix iv)+v = r.n j at ev
    change r.n (ix ix')+x = r.n j at ex
    change r.n (ix iy)+y = r.n j at ey
    have B : r.n (ix ix')-r.n (ix iy) = (y-u)-(x-u) := by omega
    have C : r.n (ix iv)-r.n (ix iy) = (y-u)-(v-u) := by omega
    have D : r.n (ix iu)-r.n (ix iy) = y-u := by omega
    refine wide_original_excludes r few power (ix iy) (ix ix') (ix iv) (ix iu)
      (by omega) (by omega) (by omega) (by omega) ?_
    rw [B,C,D]
    exact bad.flip (by omega) (by omega)

/-- Specialization when the table supplies every relevant dilation. -/
theorem wide_turn_core {K N q a A u v x y b c d h : ℕ}
    {rev : Bool} {j : Fin K} {ix : Fin 11 → Fin K} {s : Fin 11 → ℕ}
    (r : Row K N q a) (few : K ≤ 21) (power : q < 2^3200)
    (link : TurnLink r rev j ix A s)
    (hu : u ∈ Set.range s) (hv : v ∈ Set.range s)
    (hx : x ∈ Set.range s) (hy : y ∈ Set.range s)
    (uv : u < v) (vx : v < x) (xy : x < y)
    (core : WideCore b c d) (h0 : 0 < h) (dd : y-u = h*d)
    (order : (v-u = h*b ∧ x-u = h*c) ∨
      ((y-u)-(x-u) = h*b ∧ (y-u)-(v-u) = h*c)) : False := by
  obtain ⟨b0,bc,cd,d50,clear⟩ := core
  have cap := wide_turn_diameter (u:=u) link hy
  rw [dd] at cap
  exact wide_turn_excludes r few power link hu hv hx hy uv vx xy
    ⟨b,c,d,h,b0,bc,cd,d50,h0,dd,order,clear h h0 cap⟩

end RudinSmall
