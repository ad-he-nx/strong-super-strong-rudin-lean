/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.FirstPair

@[expose] public section


namespace Rudin.Test
open RudinABC

/-- Build all subproducts while discarding repetitions after each stage. -/
def products : List ℕ → List ℕ
  | [] => [1]
  | p :: ps => let ds := products ps
               (ds ++ ds.map (p * ·)).dedup

theorem product_mem {l t : List ℕ} (h : l.Sublist t) : l.prod ∈ products t := by
  induction h with
  | slnil => simp [products]
  | cons p _ ih => simp only [products,List.mem_dedup,List.mem_append]; exact .inl ih
  | cons_cons p _ ih =>
    simp only [products,List.mem_dedup,List.mem_append,List.prod_cons]
    exact .inr (List.mem_map.mpr ⟨_,ih,rfl⟩)

def divisors (N : ℕ) := products N.primeFactorsList

theorem divisor_mem {u N : ℕ} (hn : N ≠ 0) (hd : u ∣ N) : u ∈ divisors N := by
  have he := product_mem (Nat.primeFactorsList_sublist_of_dvd hd hn)
  rwa [Nat.prod_primeFactorsList (ne_zero_of_dvd_ne_zero hn hd)] at he

def byRoot (n q b : ℕ) : Bool :=
  if 0 < b ∧ b < q ∧ Nat.gcd (b^2) q = 1 then decide (hits n q b ≤ n) else true

def byPair (n q d u : ℕ) : Bool :=
  let w := q*d/u
  if u < w ∧ (w-u)%2 = 0 then byRoot n q ((w-u)/2) else true

def pairRow (n q : ℕ) : Bool :=
  if 4 ≤ n ∧ 4 ≤ columns q ∧ n < 2^columns q then
    (List.range' 1 (firstLimit n)).all fun d =>
      (divisors (q*d)).all (byPair n q d)
  else true

def pairTest (q : ℕ) := (List.range (2^columns q)).all (fun n => pairRow n q)

variable {n q b : ℕ}

theorem byRoot_ok (hq : 840 ≤ q) (hn : 4 ≤ n)
    (he : ∀ (a : ℤ) (v : ℕ → ℕ), ¬ Rival n q a v) : byRoot n q b = true := by
  rw [byRoot]
  split
  next hb =>
    apply decide_eq_true
    rw [hits_eq]
    by_contra! hbad
    obtain ⟨s,w,hl,c⟩ := extract hbad
    have hc : IsCoprime ((b:ℤ)^2) q := by
      rw [Int.isCoprime_iff_gcd_eq_one]
      simpa [Int.gcd_def] using hb.2.2
    have hcp : IsCoprime (q*s+(b:ℤ)^2) (q:ℤ) := by
      obtain ⟨x,y,hxy⟩ := hc
      exact ⟨x,y-x*s,by linarith⟩
    have hp := hb.1
    exact he _ _ ⟨c,hn,by omega,by positivity,hcp,by omega,by omega⟩
  · rfl

theorem pairRow_ok (hq : 840 ≤ q) (he : ∀ (a : ℤ) (v : ℕ → ℕ), ¬ Rival n q a v) :
    pairRow n q = true := by
  rw [pairRow]
  split
  next h =>
    refine List.all_eq_true.mpr fun d _ => List.all_eq_true.mpr fun u _ => ?_
    dsimp [byPair]
    split
    · exact byRoot_ok hq h.1 he
    · rfl
  · rfl

theorem pair_reject {v : ℕ → ℕ} (r : Rival n (q:ℤ) ((b:ℤ)^2) v)
    (hf : FirstAt q n) (hs : n < slots q) (hb : 0 < b) (hb' : b < q) :
    pairRow n q = false := by
  obtain ⟨hd,hg⟩ := r.first_gap hf
  obtain ⟨u,hu,he⟩ := r.first_roots
  rw [Int.natAbs_natCast] at he
  have ht := r.four_columns
  rw [Int.natAbs_natCast] at ht
  have hq : 0 < q := by omega
  rw [slots_eq hq] at hs
  rw [pairRow,ite_eq_left (And.intro r.many (And.intro ht hs))]
  apply Bool.eq_false_iff.mpr
  intro h
  have hh := List.all_eq_true.mp h (v 1) (List.mem_range'_1.mpr ⟨hd,by omega⟩)
  have hc := List.all_eq_true.mp hh u (divisor_mem (by positivity) (dvd_of_mul_right_eq _ he.symm))
  have hgcd : Nat.gcd (b^2) q = 1 := by
    simpa [Int.gcd_def] using Int.isCoprime_iff_gcd_eq_one.mp r.primitive
  dsimp only [byPair] at hc
  rw [he,Nat.mul_div_cancel_left _ hu,ite_eq_left (by omega),show (u+2*b-u)/2=b by omega,
    byRoot,ite_eq_left (And.intro hb (And.intro hb' hgcd)),decide_eq_true_eq,hits_eq] at hc
  exact r.many_hits.not_ge hc

theorem pair_iff (hq : 840 ≤ q) :
    pairTest q = true ↔ ∀ (n : ℕ) (a : ℤ) (v : ℕ → ℕ), ¬ Rival n q a v := by
  constructor
  · intro h n a v r
    obtain ⟨k,b,w,_,hf,hs,hb,hb',r'⟩ := r.first_window
    rw [Int.natAbs_natCast] at hs hb'
    have hc := pair_reject r' hf hs hb hb'
    rw [slots_eq (by omega)] at hs
    exact Bool.false_ne_true (hc.symm.trans (List.all_eq_true.mp h k (List.mem_range.mpr hs)))
  · intro h
    exact List.all_eq_true.mpr fun n _ => pairRow_ok hq (h n)

end Rudin.Test
