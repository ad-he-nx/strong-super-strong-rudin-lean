module

public import Pivot.Lift
public import OAI.NumberTheory.Beal.Numerics

@[expose] public section
set_option autoImplicit false

noncomputable section
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Beal.Cyclic.Fiber
open Real
open scoped Classical
namespace RudinPivot


/-! Compare the envelope and bound in OpenAI, Beal/Cyclic/FiberGlobal.
Here the image is taken on the actual ratios. The scale is free of any
equivariance requirement and the correction is allowed to be negative. -/

def safe (r : Qbar) := r ≠ 0 ∧ r ≠ 1 ∧ r ≠ -1

lemma safe.inv {r : Qbar} (h : safe r) : safe r⁻¹ := by
  simpa [safe, inv_eq_iff_eq_inv] using h

lemma Tri.Lift.safe {z : Tri} (h : z.Good) (r : z.Lift) (i : Bool) :
    safe (r.a i / r.b) := by
  have n := neg_ne_zero.mpr h.hv
  have e := r.ratio i
  have u : z.u / -z.v ≠ 0 := div_ne_zero h.hu n
  have v : z.u / -z.v ≠ 1 := fun e => h.ne ((div_eq_one_iff_eq n).mp e)
  refine ⟨?_,?_,?_⟩ <;> intro he
  · exact u (by rw [← e,he]; norm_num)
  · exact v (by rw [← e,he]; norm_num)
  · exact v (by rw [← e,he]; norm_num)

variable {ι : Type} [Fintype ι] [Nonempty ι]

omit [Nonempty ι] in
lemma makeCover (w : Qbar) (r : ι → Qbar)
    (avoid : ∀ i, safe (r i))
    (maps : ∀ (σ : Qbar →+* Qbar) i, ∃ j, σ (r i) = r j) :
    ∃ R : Finset Qbar, (∀ i, r i ∈ R) ∧ R.card ≤ 2 * Fintype.card ι ∧
       (∀ z ∈ R, safe z) ∧ inverseStable w R := by
  let S := Finset.univ.image r
  have m i : r i ∈ S := Finset.mem_image_of_mem r (Finset.mem_univ _)
  have c : S.card ≤ Fintype.card ι := by simpa [S] using
    (Finset.card_image_le (s:=Finset.univ) (f:=r))
  have rep (x : Qbar) (hx : x ∈ S) : ∃ i, x = r i := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact ⟨i,rfl⟩
  refine ⟨S ∪ S.image Inv.inv, fun i => Finset.mem_union_left _ (m i), ?_, ?_, ?_⟩
  · rw [two_mul]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add c (Finset.card_image_le.trans c))
  · intro z hz
    rcases Finset.mem_union.mp hz with hz|hz
    · obtain ⟨i,rfl⟩ := rep z hz
      exact avoid i
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨i,rfl⟩ := rep x hx
    exact (avoid i).inv
  intro z hz σ
  have ms (x : Qbar) (hx : x ∈ S) : σ x ∈ S := by
    obtain ⟨i,rfl⟩ := rep x hx
    obtain ⟨j,he⟩ := maps σ i
    rw [he]
    exact m j
  rcases Finset.mem_union.mp hz with hz|hz
  · exact ⟨fun _ => Finset.mem_union_left _ (ms _ hz), fun _ =>
      Finset.mem_union_right _ (Finset.mem_image_of_mem Inv.inv (ms _ hz))⟩
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
  rw [map_inv₀,inv_inv]
  exact ⟨fun _ => Finset.mem_union_right _ (Finset.mem_image_of_mem Inv.inv (ms _ hx)),
    fun _ => Finset.mem_union_left _ (ms _ hx)⟩

abbrev Slots := Fin 3 × Bool

variable {p : Nat.Primes}

def At (p : Nat.Primes) (σ : Qbar →+* Ext p) (z : Tri) (c : ℝ) : Prop :=
  Seen p (σ z.u) (σ z.v) (σ z.t) c

lemma localLine {z : Tri} (σ : Qbar →+* Ext p) (r : z.Lift) {d : ℝ}
    (h : LocalTest p (σ z.u) (σ z.v) d) :
    ∃ f : Bool → ℝ,
      (∀ i, Shape.square.Local p four.q (σ (r.a i) / σ r.b) (f i)) ∧
      2*d ≤ ∑ i, f i := by
  have e : (σ (r.a true) / σ r.b)^2 = σ z.u / (-σ z.v) := by
    rw [← map_div₀, ← map_pow,r.ratio,map_div₀,map_neg]
  obtain ⟨x,y,hx,hy,ge⟩ := h _ e
  refine ⟨fun i => bif i then x else y, ?_, ?_⟩
  · rintro (_|_)
    · rw [r.mate,map_neg,neg_div]
      exact hy
    exact hx
  rw [Fintype.sum_bool]
  exact ge

lemma localSlots {z : Tri} (h : z.Good) (σ : Qbar →+* Ext p) (r : ∀ k, (z.rot k).Lift)
    {c : ℝ} (seen : At p σ z c) :
    ∃ f : Slots → ℝ,
      (∀ i, Shape.square.Local p four.q (σ ((r i.1).a i.2) / σ (r i.1).b) (f i) ∧
      Shape.square.padMin (σ ((r i.1).a i.2)) (σ (r i.1).b) ≤ 0) ∧
      6*c ≤ ∑ i, (f i + Shape.square.padMin (σ ((r i.1).a i.2)) (σ (r i.1).b)) := by
  obtain ⟨d₀,d₁,d₂,h₀,h₁,h₂,mean⟩ := seen
  let d : Fin 3 → ℝ := ![d₀,d₁,d₂]
  have tests (k : Fin 3) : LocalTest p (σ (z.rot k).u) (σ (z.rot k).v) (d k) := by
    obtain rfl|rfl|rfl : k=0 ∨ k=1 ∨ k=2 := by omega
    · exact h₀
    · exact h₁
    · exact h₂
  choose f loc ge using fun k => localLine σ (r k) (tests k)
  let w := spread p (σ z.u) (σ z.v) (σ z.t)
  have pad (i : Slots) : Shape.square.padMin (σ ((r i.1).a i.2)) (σ (r i.1).b) =
      -w / 6 := by
    obtain ⟨k,b⟩ := i
    rw [Tri.Lift.pad (h.rot k) σ (r k)]
    have same : spread p (σ (z.rot k).u) (σ (z.rot k).v) (σ (z.rot k).t) = w := by
      obtain rfl|rfl|rfl : k=0 ∨ k=1 ∨ k=2 := by omega
      · rfl
      · exact rotateWidth ..
      · exact (rotateWidth ..).trans (rotateWidth ..)
    rw [same]
  refine ⟨fun i => f i.1 i.2, fun i => ⟨loc _ _, ?_⟩, ?_⟩
  · rw [pad i]
    linarith [show 0 ≤ w from width_nn ..]
  simp only [pad, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  rw [Fintype.sum_prod_type, Fin.sum_univ_three]
  have hsum : 3*(c + w/6) ≤ d 0 + d 1 + d 2 := mean
  norm_num at ge ⊢
  linarith only [ge 0, ge 1, ge 2, hsum]

lemma cost (n : ℕ) (hn : 0 < n) (le : n ≤ 192) :
    Shape.square.delta + max 0 (log ((Shape.square.n:ℝ) * n / 2) + budget four.q)
        ≤ 5.20 := by
  have h : Shape.square.delta + max 0 (log 192 + budget four.q) ≤ 5.20 := by
    simp [Shape.delta,Shape.e,budget,Fiber.q]
    beal_num
  refine le_trans ?_ h
  apply add_le_add le_rfl
  apply max_le_max le_rfl
  apply add_le_add _ le_rfl
  rw [show ((Shape.square.n:ℝ)*n/2)=(n:ℝ) by norm_num [Shape.n]]
  exact log_le_log (by positivity) (by exact_mod_cast le)

theorem transfer (glo : Global Shape.Local)
    {g : Nat.Primes → ℝ} {G H : ℝ} (sum : HasPrimeSum g G) (pos : 0 < H)
    (T : ι → Tri) (card : Fintype.card ι = 16)
    (good : ∀ i, (T i).Good)
    (stable : ∀ (σ : Qbar →+* Qbar) i, ∃ j, Tri.map σ (T i) = T j)
    (arch : ∀ (σ : Qbar →+* ℂ) i k, ((T i).rot k).Arch σ H)
    (loc : ∀ (p : Nat.Primes) (σ : Qbar →+* Ext p),
        ∃ f : ι → ℝ, (∀ i, At p σ (T i) (f i)) ∧ 16 * g p ≤ ∑ i, f i) :
    G ≤ max 9 (log (2*H)) + 5.20 := by
  let A := max 9 (log (2*H))
  let r (i : ι) (k : Fin 3) := (Tri.mkLift ((good i).rot k)).some
  let a (j : ι × Slots) := (r j.1 j.2.1).a j.2.2
  let b (j : ι × Slots) := (r j.1 j.2.1).b
  have avoid (j : ι × Slots) : safe (a j / b j) :=
    Tri.Lift.safe ((good j.1).rot j.2.1) (r j.1 j.2.1) j.2.2
  have maps (σ : Qbar →+* Qbar) (j : ι × Slots) :
      ∃ l, σ (a j / b j) = a l / b l := by
    obtain ⟨i,k,t⟩ := j
    obtain ⟨i',he⟩ := stable σ i
    let z := (T i).rot k
    have step : Tri.map σ z = (T i').rot k := by unfold z; rw [Tri.mapRot,he]
    have e : (σ (a (i,k,t) / b (i,k,t)))^2 = (a (i',k,true) / b (i',k,true))^2 := by
      change (σ ((r i k).a t / (r i k).b))^2 = ((r i' k).a true / (r i' k).b)^2
      rw [← map_pow, (r i k).ratio, (r i' k).ratio, map_div₀, map_neg]
      change σ z.u / -σ z.v = _
      rw [← step]
      rfl
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with e|e
    · exact ⟨(i',k,true),e⟩
    refine ⟨(i',k,false),?_⟩
    rw [e]
    change -((r i' k).a true / (r i' k).b) = (r i' k).a false / (r i' k).b
    rw [(r i' k).mate, neg_div]
  obtain ⟨w,hw⟩ := Shape.square.exists_root Qbar
  obtain ⟨R,mem,rc,ok,eq⟩ := makeCover w (fun i => a i / b i) avoid maps
  have rcn := Finset.card_pos.mpr ⟨_,mem (Classical.ofNonempty)⟩
  have rcl : R.card ≤ 192 := by simpa [Slots,card] using rc
  have ca : 9 + primeSum (fun _ => 0) ≤ A := by
    rw [HasPrimeSum.zero.eq,add_zero]
    exact le_max_left ..
  rw [← sum.eq]
  refine (glo Shape.square w R a b four.q A g _ hw eq ok mem four.one_lt_q
    sum.fin HasPrimeSum.zero.fin ?_ ?_ ca).trans ?_
  · intro j σ
    exact (Tri.Lift.arch ((good j.1).rot j.2.1) pos (arch σ j.1 j.2.1) (r j.1 j.2.1)
      j.2.2).trans (le_max_right ..)
  · intro p σ
    obtain ⟨c,s,h⟩ := loc p σ
    choose u test goodMean using fun i => localSlots (good i) σ (r i) (s i)
    refine ⟨fun j => u j.1 j.2,fun j => test j.1 j.2,?_⟩
    rw [Fintype.sum_prod_type]
    refine le_trans ?_ (Finset.sum_le_sum fun i _ => goodMean i)
    rw [← Finset.mul_sum]
    norm_num [Slots, card]
    linarith
  rw [add_assoc]
  exact add_le_add le_rfl (cost R.card rcn rcl)

end RudinPivot
