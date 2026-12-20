/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.RankOne

@[expose] public section


namespace Rudin.Elliptic.Split
variable (E : Split) {P Q : E.Pt}

/-- Torsion in the outer component has exponent at most two. -/
def Clean : Prop :=
  ∀ R : E.Pt, E.Outer R → ∀ m : ℤ, 0 < m → m • (R+R) = 0 → R+R=0

def OddClass (P : E.Pt) : Prop :=
  ∀ R : E.Pt, E.Outer R → P+P ≠ (R+R)+(R+R)

theorem odd_class (hp : E.Outer P) (h : ¬ E.Twice P) (ht : ¬ E.Twice (P-E.tors)) :
    E.OddClass P := by
  intro R hr he
  have hh : P-(R+R)+(P-(R+R)) = 0 := by
    rw [show P-(R+R)+(P-(R+R)) = (P+P)-((R+R)+(R+R)) by abel,he,sub_self]
  rcases E.two_torsion (E.outer_sub hp (E.outer_double hr)) hh with hz|hz
  · exact h ⟨R,hr,(sub_eq_zero.mp hz).symm⟩
  · exact ht ⟨R,hr,by rw [←hz]; abel⟩

theorem clean_pos (hc : E.Clean) (hp : E.Outer P) (ht : P+P ≠ 0) : 0 < E.height P := by
  by_contra! h
  obtain ⟨m,hm,he⟩ := E.height_zero_multiple hp (le_antisymm h (E.height_pos hp))
  apply ht
  apply hc P hp m (by exact_mod_cast hm)
  rw [zsmul_add,natCast_zsmul,he,add_zero]

theorem reduce_relation (hc : E.Clean) (hp : E.Outer P) (hq : E.Outer Q)
    {m l : ℤ} (hm : 0 < m) (h : m • (Q+Q) = l • (P+P)) :
    ∃ s k : ℤ, 0 < s ∧ IsCoprime s k ∧ s • (Q+Q) = k • (P+P) := by
  have hg := Int.gcd_pos_of_ne_zero_left l hm.ne'
  obtain ⟨s,k,hsk,he,hf⟩ := Int.exists_gcd_one hg
  have hg' : (0:ℤ) < m.gcd l := by exact_mod_cast hg
  have hs : 0 < s := pos_of_mul_pos_left (he ▸ hm : 0 < s*(m.gcd l:ℤ)) hg'.le
  refine ⟨s,k,hs,Int.isCoprime_iff_gcd_eq_one.mpr hsk,?_⟩
  let R := s • Q - k • P
  have hh : R+R = s • (Q+Q) - k • (P+P) := by
    unfold R
    rw [zsmul_add,zsmul_add]
    abel
  have hr : E.Outer R := E.outer_sub (E.outer_int hq _) (E.outer_int hp _)
  apply sub_eq_zero.mp
  rw [←hh]
  apply hc R hr _ hg'
  rw [hh,zsmul_sub,←mul_smul,←mul_smul,mul_comm _ s,mul_comm _ k,←he,←hf,h,sub_self]

theorem bezout_point (hp : E.Outer P) (hq : E.Outer Q) {s k : ℤ}
    (hc : IsCoprime s k) (h : s • (Q+Q) = k • (P+P)) :
    ∃ G : E.Pt, E.Outer G ∧ s • (G+G) = P+P ∧ k • (G+G) = Q+Q := by
  obtain ⟨u,v,he⟩ := hc
  let G := u • P+v • Q
  have hh : G+G=u • (P+P)+v • (Q+Q) := by
    unfold G
    rw [zsmul_add,zsmul_add]
    abel
  refine ⟨G,E.outer_add (E.outer_int hp _) (E.outer_int hq _),?_,?_⟩
  · rw [hh,zsmul_add,smul_comm s v,h,smul_comm s u,←mul_smul,←mul_smul,←add_zsmul,he,one_zsmul]
  · rw [hh,zsmul_add,smul_comm k u,←h,smul_comm k v,←mul_smul,←mul_smul,←add_zsmul,he,one_zsmul]

theorem odd_coeff (h : E.OddClass P) (he : E.Twice (Q-P))
    {G : E.Pt} (hg : E.Outer G) {k : ℤ} (hh : k • (G+G) = Q+Q) : Odd k := by
  rcases Int.even_or_odd k with ⟨a,ha⟩|ho
  · exfalso
    obtain ⟨R,hr,he⟩ := he
    apply h _ (E.outer_sub (E.outer_int hg a) hr)
    rw [show a • G-R+(a • G-R)+(a • G-R+(a • G-R)) =
      (a+a) • (G+G)-(R+R+(R+R)) by rw [add_zsmul,zsmul_add]; abel,←ha,hh,he]
    abel
  · exact ho

end Rudin.Elliptic.Split
