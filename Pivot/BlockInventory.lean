module

public import Pivot.WindowPrimeList

@[expose] public section

/-! Extend the same superset of the odd primes through 2521 inclusive. -/
set_option autoImplicit false
noncomputable section
namespace RudinWindow

theorem b1278 : Block 1278 1310 8 7847180393271572061042391 := by
  unfold Block
  decide +kernel

theorem b1310 : Block 1310 1342 3 2312163473 := by
  unfold Block
  decide +kernel

theorem b1342 : Block 1342 1374 4 3497040203219 := by
  unfold Block
  decide +kernel

theorem b1374 : Block 1374 1406 2 1932019 := by
  unfold Block
  decide +kernel

theorem b1406 : Block 1406 1438 5 5858929679239673 := by
  unfold Block
  decide +kernel

theorem b1438 : Block 1438 1470 5 6404978019593941 := by
  unfold Block
  decide +kernel

theorem b1470 : Block 1470 1502 7 16009434407262415680133 := by
  unfold Block
  decide +kernel

theorem b1502 : Block 1502 1534 4 5344722226331 := by
  unfold Block
  decide +kernel

theorem b1534 : Block 1534 1566 4 5786752590589 := by
  unfold Block
  decide +kernel

theorem b1566 : Block 1566 1598 6 15634475712494203723 := by
  unfold Block
  decide +kernel

theorem b1598 : Block 1598 1630 7 28511169808817619496687 := by
  unfold Block
  decide +kernel

theorem b1630 : Block 1630 1662 2 2712509 := by
  unfold Block
  decide +kernel

theorem b1662 : Block 1662 1694 5 13167667674185117 := by
  unfold Block
  decide +kernel

theorem b1694 : Block 1694 1726 5 14611117446036341 := by
  unfold Block
  decide +kernel

theorem b1726 : Block 1726 1758 5 16068366796225897 := by
  unfold Block
  decide +kernel

theorem b1758 : Block 1758 1790 6 31411727106794172421 := by
  unfold Block
  decide +kernel

theorem b1790 : Block 1790 1822 2 3261611 := by
  unfold Block
  decide +kernel

theorem b1822 : Block 1822 1854 4 11399316700039 := by
  unfold Block
  decide +kernel

theorem b1854 : Block 1854 1886 6 42943091729407914043 := by
  unfold Block
  decide +kernel

theorem b1886 : Block 1886 1918 4 13100254651999 := by
  unfold Block
  decide +kernel

theorem b1918 : Block 1918 1950 4 14018698051429 := by
  unfold Block
  decide +kernel

theorem b1950 : Block 1950 1982 4 14938525835537 := by
  unfold Block
  decide +kernel

theorem b1982 : Block 1982 2014 6 63677945760295669009 := by
  unfold Block
  decide +kernel

theorem b2014 : Block 2014 2046 5 34184185242151709 := by
  unfold Block
  decide +kernel

theorem b2046 : Block 2046 2078 3 8762916391 := by
  unfold Block
  decide +kernel

theorem b2078 : Block 2078 2110 5 39667486059740711 := by
  unfold Block
  decide +kernel

theorem b2110 : Block 2110 2142 6 92590841462903416769 := by
  unfold Block
  decide +kernel

theorem b2142 : Block 2142 2174 4 21666097543787 := by
  unfold Block
  decide +kernel

theorem b2174 : Block 2174 2206 3 10479135671 := by
  unfold Block
  decide +kernel

theorem b2206 : Block 2206 2238 5 53603605907188163 := by
  unfold Block
  decide +kernel

theorem b2238 : Block 2238 2270 6 131243087082601128097 := by
  unfold Block
  decide +kernel

theorem b2270 : Block 2270 2302 6 142331249090293524029 := by
  unfold Block
  decide +kernel

theorem b2302 : Block 2302 2334 3 12449118967 := by
  unfold Block
  decide +kernel

theorem b2334 : Block 2334 2366 5 71212615484344871 := by
  unfold Block
  decide +kernel

theorem b2366 : Block 2366 2398 6 182811293610836059357 := by
  unfold Block
  decide +kernel

theorem b2398 : Block 2398 2430 5 81939515418227881 := by
  unfold Block
  decide +kernel

theorem b2430 : Block 2430 2462 4 35794459317041 := by
  unfold Block
  decide +kernel

theorem b2462 : Block 2462 2494 5 93318881918649323 := by
  unfold Block
  decide +kernel

theorem b2494 : Block 2494 2522 3 15781467563 := by
  unfold Block
  decide +kernel

theorem inventory_big : Block 3 2522 387 12141621474652695276720017715926751710067387312355225203892947764109974166081964227789709064000257277910480976393676053044302642849253653162955263305536821073598152388942653544997320159558926176747785054557335427636236206544560570190595523723632167703863110041623059874431341856693336829227573559356674248532418210767938376407695692236776719490754858853559391483397418338142136710431780809027139023972160633548292884424858769950357256627299328226095604375416471800936013192272198300966803607213795496234662510303833086371213185921451147963121250054443475408874124841171278148532976993790338557597144984685201667332202864823045508638814501361507135364009796541603785467820513651119298419799052460060510631071123182650814687400459985384293141779284810266196783509409143626910908844024367740042212559680001760632141376219410597606763848412637048694400905957266427113098424233177013126211704439478143763247477375386359897163247098150602056574857090500240919244768847355932095173499982534632908132533093768056062790523748727591259939232395723436830972725317673792530756022991616465692392615172285542897256330577111099437254267451545 := by
  have a0 := inventory
  have a1 := a0.join b1278 (by decide) (by decide)
  have a2 := a1.join b1310 (by decide) (by decide)
  have a3 := a2.join b1342 (by decide) (by decide)
  have a4 := a3.join b1374 (by decide) (by decide)
  have a5 := a4.join b1406 (by decide) (by decide)
  have a6 := a5.join b1438 (by decide) (by decide)
  have a7 := a6.join b1470 (by decide) (by decide)
  have a8 := a7.join b1502 (by decide) (by decide)
  have a9 := a8.join b1534 (by decide) (by decide)
  have a10 := a9.join b1566 (by decide) (by decide)
  have a11 := a10.join b1598 (by decide) (by decide)
  have a12 := a11.join b1630 (by decide) (by decide)
  have a13 := a12.join b1662 (by decide) (by decide)
  have a14 := a13.join b1694 (by decide) (by decide)
  have a15 := a14.join b1726 (by decide) (by decide)
  have a16 := a15.join b1758 (by decide) (by decide)
  have a17 := a16.join b1790 (by decide) (by decide)
  have a18 := a17.join b1822 (by decide) (by decide)
  have a19 := a18.join b1854 (by decide) (by decide)
  have a20 := a19.join b1886 (by decide) (by decide)
  have a21 := a20.join b1918 (by decide) (by decide)
  have a22 := a21.join b1950 (by decide) (by decide)
  have a23 := a22.join b1982 (by decide) (by decide)
  have a24 := a23.join b2014 (by decide) (by decide)
  have a25 := a24.join b2046 (by decide) (by decide)
  have a26 := a25.join b2078 (by decide) (by decide)
  have a27 := a26.join b2110 (by decide) (by decide)
  have a28 := a27.join b2142 (by decide) (by decide)
  have a29 := a28.join b2174 (by decide) (by decide)
  have a30 := a29.join b2206 (by decide) (by decide)
  have a31 := a30.join b2238 (by decide) (by decide)
  have a32 := a31.join b2270 (by decide) (by decide)
  have a33 := a32.join b2302 (by decide) (by decide)
  have a34 := a33.join b2334 (by decide) (by decide)
  have a35 := a34.join b2366 (by decide) (by decide)
  have a36 := a35.join b2398 (by decide) (by decide)
  have a37 := a36.join b2430 (by decide) (by decide)
  have a38 := a37.join b2462 (by decide) (by decide)
  have a39 := a38.join b2494 (by decide) (by decide)
  exact a39

set_option exponentiation.threshold 4096 in
theorem primes_2522 :
    (strip 3 2522).card = 387 ∧ 2^3740 ≤ ∏ p ∈ strip 3 2522, p := by
  refine ⟨inventory_big.1,?_⟩
  rw [inventory_big.2]
  decide +kernel

theorem large_price {S : Finset ℕ} {K : ℕ} (lo : 402 ≤ K) (size : S.card+15=K)
    (ps : ∀ p ∈ S, p.Prime ∧ 3 ≤ p) :
    0.693 * (3740 + 11*((K:ℝ)-402)) ≤ ∑ p ∈ S, Real.log (p:ℝ) := by
  have p := price (by decide : 0 < 2522) ps
  rw [primes_2522.1] at p
  norm_num only [Nat.cast_ofNat] at p
  have bound := Real.log_le_log (by positivity : (0:ℝ)<2^3740)
    (show (2:ℝ)^3740 ≤ ((∏ p ∈ strip 3 2522, p : ℕ):ℝ) by exact_mod_cast primes_2522.2)
  rw [Real.log_pow,Nat.cast_ofNat] at bound
  have b := Real.log_le_log (by norm_num : (0:ℝ)<2^11)
    (show (2:ℝ)^11 ≤ 2522 by norm_num)
  rw [Real.log_pow,Nat.cast_ofNat] at b
  have gap : 11 * 0.693 ≤ Real.log 2522 := by linarith only [b,Real.log_two_gt_d9]
  have sz : (S.card:ℝ)+15 = K := by exact_mod_cast size
  have cap : (402:ℝ) ≤ K := by exact_mod_cast lo
  have pos : 0 ≤ (S.card:ℝ) - 387 := by linarith only [sz,cap]
  linarith only [p,bound,Real.log_two_gt_d9,sz,mul_le_mul_of_nonneg_left gap pos]

end RudinWindow
