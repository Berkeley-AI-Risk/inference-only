/-
  Unconditional pre-gate `abs(arg0)` wires (`absPreWires`, `w3740`, `w3741`, `w5169`)
  and upper-48-bit zero-detect (`w3793 && w3794`, `w2456`, `w2439`) for `stories260k_core`.
  Depends ONLY on `dpArg0Wires` (no `7/6220/6431` gating, valid across all 104 PCs).
-/

import Std.Tactic.BVDecide
import Stories260k.Proof.CoreDatapathDiv

namespace Stories260k.Proof.CoreDatapathAbs

open Stories260k Stories260k.Primitives Stories260k.Netlist Stories260k.Generated.Service
open Stories260k.Proof.ConeEngine Stories260k.Proof.ArithCommon
open Stories260k.Proof.CoreControlCones Stories260k.Proof.CoreControl
open Stories260k.Proof.CoreDatapathCones Stories260k.Proof.CoreDatapathMux
open Stories260k.Proof.CoreDatapathDiv

def absPreWires : Array WireId := #[696, 3850, 3846, 2501, 2496, 4731, 2487, 2481, 2470, 5233, 5234, 6492, 3800, 3797, 3796, 2433, 2430, 2424, 2422, 2420, 2418, 2416, 2414, 2412, 2410, 2408, 2406, 2404, 2402, 2400, 2397, 2392, 3742, 2384, 2380, 2376, 2372, 2368, 2363, 2361, 2359, 2355, 2353, 2351, 2348, 2341, 2339, 2334, 2332, 2330, 2328, 2326, 2324, 2322, 2320, 2318, 2316, 2314, 2312, 2310, 2308, 2306, 2304, 2296]

abbrev absPreMaskInv : BitVec 64 := 0x000040001A110000#64
abbrev absPreMaskXor : BitVec 64 := 0x0000020000007026#64

abbrev absPreVal (arg0 absA : BitVec 64) : BitVec 64 :=
  absA ^^^ absPreMaskInv ^^^ (arg0 &&& absPreMaskXor)

private def absPreS0Indices : Array Nat := #[2601, 2602, 2617, 2740, 2770, 2840, 2841, 2842, 2843, 3051, 3052, 3053, 3054, 3055, 3186, 3189, 3190, 3191, 3192, 3193, 3194, 3195, 3196, 3197, 3198, 3247, 3258]
private def absPreS0Cells : Array CombCell := #[
  .lut2 0x1 6861 693 696,
  .lut3 0x1 6746 690 693 696,
  .lut4 0x1 6863 654 657 660 663,
  .lut3 0x1 6862 675 678 681,
  .lut4 0x100 6748 684 687 690 6861,
  .lut2 0x8 3850 696 2159,
  .lut3 0xb4 2501 6746 2159 687,
  .lut4 0x4fb0 2496 687 6746 2159 684,
  .lut3 0xe0 3846 693 696 2159,
  .lut2 0x4 4731 6748 2159,
  .lut2 0x4 6749 681 6748,
  .lut4 0x4000 5169 666 6751 6748 6862,
  .lut4 0x2 6750 6748 675 678 681,
  .lut4 0x4fb0 2487 681 6748 2159 678,
  .lut4 0x4fb0 2481 678 6749 2159 675,
  .lut3 0xb4 6492 5169 2159 663,
  .lut3 0x70 6756 6863 5169 2159,
  .lut4 0x1000 6757 648 651 5169 6863,
  .lut3 0x2 6755 5169 660 663,
  .lut3 0xb0 3800 663 5169 2159,
  .lut4 0x95aa 2433 651 6863 5169 2159,
  .lut4 0xfd00 3797 5169 660 663 2159,
  .lut3 0xb4 2470 6750 2159 672,
  .lut4 0x4fb0 5233 672 6750 2159 669,
  .lut4 0x8f70 5234 6751 6750 2159 666,
  .lut4 0xf807 2430 651 2159 6756 648,
  .lut3 0xd0 3796 6755 657 2159
]
private theorem absPreS0Valid : checkConeCells serviceNetlist absPreS0Indices absPreS0Cells = true := by native_decide

private def absPreS1Indices : Array Nat := #[2613, 2769, 2773, 3058, 3248, 3249, 3250, 3251, 3252, 3253, 3254, 3255, 3256, 3257, 3301, 3302, 3303, 3304, 3305, 3337, 3338, 3339]
private def absPreS1Cells : Array CombCell := #[
  .lut4 0x1 6759 636 639 642 645,
  .lut2 0x1 6764 615 618,
  .lut4 0x2 6864 6759 627 630 633,
  .lut3 0x10 6865 621 624 6864,
  .lut3 0xb4 2424 6757 2159 645,
  .lut4 0x4fb0 2422 645 6757 2159 642,
  .lut4 0x8f70 2416 6759 6757 2159 633,
  .lut3 0x40 6760 633 6759 6757,
  .lut3 0x70 6762 6757 6864 2159,
  .lut3 0x70 6763 6757 6865 2159,
  .lut4 0x4000 3741 612 6764 6865 6757,
  .lut4 0x200 6761 6759 630 633 6757,
  .lut4 0xfd00 6758 6757 642 645 2159,
  .lut4 0x95aa 2406 618 6757 6865 2159,
  .lut3 0xb4 2414 6760 2159 630,
  .lut2 0x6 2410 624 6762,
  .lut4 0xf807 2408 624 2159 6762 621,
  .lut4 0xf807 2404 618 2159 6763 615,
  .lut4 0xf40b 2402 6764 2159 6763 612,
  .lut3 0xb4 2412 6761 2159 627,
  .lut2 0x6 2420 639 6758,
  .lut4 0xf807 2418 639 2159 6758 636
]
private theorem absPreS1Valid : checkConeCells serviceNetlist absPreS1Indices absPreS1Cells = true := by native_decide

private def absPreS2Indices : Array Nat := #[2744, 2752, 2755, 3035, 3036, 3044, 3046, 3047, 3048, 3180, 3183, 3184, 3244, 3245, 3246, 3307, 3308, 3309, 3310, 3311, 3312, 3313, 3314, 3315, 3316, 3317, 3318, 3319, 3320, 3321, 3322, 3323, 3333, 3334, 3335, 3391, 3392, 3393, 3394, 3395, 3396, 3412, 3413, 3414]
private def absPreS2Cells : Array CombCell := #[
  .lut2 0x1 6868 579 582,
  .lut2 0x1 6867 594 597,
  .lut2 0x1 6866 600 603,
  .lut2 0x1 6938 564 567,
  .lut3 0x1 6869 561 564 567,
  .lut3 0x1 6937 570 573 576,
  .lut2 0x4 3740 603 6765,
  .lut4 0x4000 6769 591 6866 6867 6765,
  .lut3 0x10 6766 600 603 6765,
  .lut4 0x100 6871 556 561 5091 6938,
  .lut2 0x4 6770 588 6769,
  .lut3 0x2 6771 6769 585 588,
  .lut4 0x1000 6774 576 585 6868 6770,
  .lut4 0x8000 6870 6868 6937 6871 6771,
  .lut4 0x1000 6776 579 582 6937 6771,
  .lut3 0xb4 2400 3741 2159 609,
  .lut4 0x4fb0 2397 609 3741 2159 606,
  .lut4 0x8f70 2392 6765 3741 2159 603,
  .lut4 0x8f70 3742 3741 3740 2159 600,
  .lut4 0x8f70 2384 3741 6766 2159 597,
  .lut4 0x8f70 2372 6769 3741 2159 588,
  .lut4 0x8f70 2368 3741 6770 2159 585,
  .lut4 0x8f70 2363 3741 6771 2159 582,
  .lut3 0x70 2355 6774 3741 2159,
  .lut4 0x8f70 2351 3741 6776 2159 567,
  .lut3 0x40 6767 597 3741 6766,
  .lut3 0x40 6772 582 3741 6771,
  .lut3 0x40 6775 573 3741 6774,
  .lut3 0x40 6777 567 3741 6776,
  .lut3 0x80 6779 6869 3741 6776,
  .lut4 0x4000 6780 556 6869 3741 6776,
  .lut2 0x8 6784 3741 6870,
  .lut4 0x1000 6768 594 597 3741 6766,
  .lut4 0x1000 6778 564 567 3741 6776,
  .lut4 0x1000 6773 579 582 3741 6771,
  .lut3 0xb4 2380 6767 2159 594,
  .lut3 0xb4 2361 6772 2159 579,
  .lut3 0xb4 2353 6775 2159 570,
  .lut3 0xb4 2348 6777 2159 564,
  .lut3 0x4b 2339 6779 2159 556,
  .lut3 0xb4 2334 6780 2159 5091,
  .lut3 0xb4 2376 6768 2159 591,
  .lut3 0xb4 2341 6778 2159 561,
  .lut3 0xb4 2359 6773 2159 576
]
private theorem absPreS2Valid : checkConeCells serviceNetlist absPreS2Indices absPreS2Cells = true := by native_decide

private def absPreS3bIndices : Array Nat := #[2846, 2850, 2851, 2852, 3110, 3237, 3241, 3242, 3325, 3326, 3327, 3328, 3330, 3331, 3336, 3397, 3398, 3399, 3400, 3401, 3402, 3403, 3404, 3405, 3406, 3408, 3409, 3410]
private def absPreS3bCells : Array CombCell := #[
  .lut2 0x4 6939 4961 6876,
  .lut3 0x1 6783 1567 5072 1570,
  .lut4 0x2 6786 6788 1567 5072 1570,
  .lut2 0x1 6872 5072 1570,
  .lut4 0x1000 6873 1564 1559 6788 6783,
  .lut2 0x8 6793 6876 6790,
  .lut4 0x1000 6875 4962 4964 6871 6790,
  .lut4 0x4000 6877 3684 6939 6871 6790,
  .lut4 0x8000 6782 6872 6871 3741 6776,
  .lut4 0x4000 6785 5092 6871 3741 6783,
  .lut4 0x4000 6787 1564 3741 6783 6870,
  .lut4 0x7f00 6789 6873 3741 6870 2159,
  .lut4 0x7f00 6792 6875 3741 6776 2159,
  .lut4 0x7f00 6795 6877 3741 6776 2159,
  .lut4 0x8f70 2332 3741 6870 2159 5072,
  .lut4 0x8f70 2326 6783 6784 2159 5092,
  .lut4 0x8f70 2322 6784 6786 2159 1564,
  .lut4 0x8f70 2316 6790 6784 2159 4962,
  .lut4 0x8f70 2310 6784 6793 2159 4961,
  .lut4 0x8f70 2308 6794 6784 2159 3684,
  .lut3 0xb4 2330 6781 2159 1570,
  .lut3 0xb4 2328 6782 2159 1567,
  .lut4 0x8f70 2324 6785 6776 2159 5094,
  .lut4 0x8f70 2320 6787 6788 2159 1559,
  .lut2 0x6 2318 4963 6789,
  .lut2 0x6 2312 4965 6792,
  .lut2 0x6 2306 1554 6795,
  .lut3 0xb4 2304 6796 2159 5009
]
private theorem absPreS3bValid : checkConeCells serviceNetlist absPreS3bIndices absPreS3bCells = true := by native_decide

private def hiZeroAIndices : Array Nat := #[2597, 2747, 2752, 2755, 2769, 2847, 2852, 3047, 3050, 3185]
private def hiZeroACells : Array CombCell := #[
  .lut2 0x1 6935 648 651,
  .lut2 0x1 6936 585 588,
  .lut2 0x1 6867 594 597,
  .lut2 0x1 6866 600 603,
  .lut2 0x1 6764 615 618,
  .lut3 0x1 7999 1554 1564 1559,
  .lut2 0x1 6872 5072 1570,
  .lut4 0x4000 6769 591 6866 6867 6765,
  .lut4 0x8000 8000 6935 6788 6764 6936,
  .lut4 0x8000 3793 7999 6769 6872 8000
]
private theorem hiZeroAValid : checkConeCells serviceNetlist hiZeroAIndices hiZeroACells = true := by native_decide

private def hiZeroBIndices : Array Nat := #[2604, 2607, 2613, 2744, 2771, 2846, 3036, 3044, 3056, 3199, 3261]
private def hiZeroBCells : Array CombCell := #[
  .lut2 0x1 7013 621 624,
  .lut3 0x1 8005 627 630 633,
  .lut4 0x1 6759 636 639 642 645,
  .lut2 0x1 6868 579 582,
  .lut4 0x8000 8013 2828 2832 2858 7013,
  .lut2 0x4 6939 4961 6876,
  .lut3 0x1 6869 561 564 567,
  .lut3 0x1 6937 570 573 576,
  .lut4 0x1000 8006 556 1567 8013 8014,
  .lut4 0x8000 8001 6939 6937 8005 8006,
  .lut4 0x8000 3794 8001 6868 6759 6869
]
private theorem hiZeroBValid : checkConeCells serviceNetlist hiZeroBIndices hiZeroBCells = true := by native_decide

private def hiZeroAuxIndices : Array Nat := #[2410, 2412, 2421, 2690, 2692, 2695, 2702, 2761, 2846, 3050, 3185, 3199, 3261, 3340, 3341]
private def hiZeroAuxCells : Array CombCell := #[
  .lut3 0xb0 2828 1560 1722 2829,
  .lut3 0xb0 2832 1560 1726 2833,
  .lut3 0xb0 2858 1560 1748 2859,
  .lut4 0x75ff 5009 1558 1560 1722 2829,
  .lut4 0x75ff 4963 1558 1560 1736 2843,
  .lut4 0x75ff 3684 1558 1560 1726 2833,
  .lut4 0x75ff 5091 1562 1560 1748 2859,
  .lut4 0x4500 8014 612 1560 1736 2843,
  .lut2 0x4 6939 4961 6876,
  .lut4 0x8000 8000 6935 6788 6764 6936,
  .lut4 0x8000 3793 7999 6769 6872 8000,
  .lut4 0x8000 8001 6939 6937 8005 8006,
  .lut4 0x8000 3794 8001 6868 6759 6869,
  .lut4 0x8f00 2439 3793 3794 2350 3648,
  .lut3 0x7 2456 3794 3793 2159
]
private theorem hiZeroAuxValid : checkConeCells serviceNetlist hiZeroAuxIndices hiZeroAuxCells = true := by native_decide

private instance {P : Bit4 → Prop} [∀ b, Decidable (P b)] : Decidable (∀ b : Bit4, P b) :=
  if h0 : P .zero then
    if h1 : P .one then
      if hx : P .x then
        if hz : P .z then
          isTrue fun b => by cases b <;> assumption
        else isFalse fun h => hz (h .z)
      else isFalse fun h => hx (h .x)
    else isFalse fun h => h1 (h .one)
  else isFalse fun h => h0 (h .zero)

private theorem lut4_0x4500_eq :
    ∀ (a vx vy vz : Bit4),
      Bit4.lut4 0x4500 a vx vy vz = Bit4.and (Bit4.not a) (Bit4.lut3 0xb0 vx vy vz) := by
  decide

private theorem lut4_0x8f00_and_factor :
    ∀ (a b c d : Bit4),
      Bit4.lut4 0x8f00 a b c d = Bit4.lut4 0x8f00 (Bit4.and a b) .one c d := by
  decide

private theorem lut3_0x7_and_factor :
    ∀ (a b c : Bit4),
      Bit4.lut3 0x7 a b c = Bit4.and (Bit4.not c) (Bit4.not (Bit4.and b a)) := by
  decide

private theorem not_and_one_eq_ofBool :
    ∀ (u : Bit4) (b : Bool),
      Bit4.not (Bit4.and .one u) = Bit4.ofBool b → u = Bit4.ofBool (!b) := by
  decide

private theorem lut2_0x4_eq_one :
    ∀ (a b : Bit4), Bit4.lut2 0x4 a b = .one → b = .one := by
  decide

private theorem lut4_0x8000_zero_a :
    ∀ (b c d : Bit4), Bit4.lut4 0x8000 .zero b c d = .zero := by
  decide

private theorem absPreS0_core (st : CircuitState) (W : Array Bit4)
    (hCells : ∀ (j : Nat) (hj : j < absPreS0Cells.size), CombCellEq st W absPreS0Cells[j])
    (s0 : BitVec 17) (sgn : Bool)
    (h2159 : W.getD 2159 .x = Bit4.ofBool sgn)
    (hs0 : wireBitsEq W (dpArg0Wires.extract 0 17) s0)
    (h6751 : W.getD 6751 .x = Bit4.ofBool (!(s0.getLsbD 9) && !(s0.getLsbD 8))) :
    let a := if sgn then -s0 else s0
    wireBitsEq W (absPreWires.extract 0 17) (a ^^^ 0x10000#17 ^^^ (s0 &&& 0x07026#17)) ∧
    W.getD 6757 .x = Bit4.ofBool (s0 == 0#17) ∧
    W.getD 5169 .x = Bit4.ofBool (s0.extractLsb' 0 11 == 0#11) := by
  dsimp only
  unpack_wire_bits
  unroll_cone_2state hCells
  reduce_bit_goals
  clear_netlist_hyps
  bv_decide

private theorem absPreS1_core (st : CircuitState) (W : Array Bit4)
    (hCells : ∀ (j : Nat) (hj : j < absPreS1Cells.size), CombCellEq st W absPreS1Cells[j])
    (s1 : BitVec 12) (z17 sgn : Bool)
    (h2159 : W.getD 2159 .x = Bit4.ofBool sgn)
    (h6757 : W.getD 6757 .x = Bit4.ofBool z17)
    (hs1 : wireBitsEq W (dpArg0Wires.extract 17 29) s1) :
    let a := if sgn then (if z17 then -s1 else ~~~s1) else s1
    wireBitsEq W (absPreWires.extract 17 29) (a ^^^ 0xD08#12) ∧
    W.getD 3741 .x = Bit4.ofBool (z17 && (s1 == 0#12)) := by
  dsimp only
  unpack_wire_bits
  unroll_cone_2state hCells
  reduce_bit_goals
  clear_netlist_hyps
  bv_decide

private theorem absPreS2_core (st : CircuitState) (W : Array Bit4)
    (hCells : ∀ (j : Nat) (hj : j < absPreS2Cells.size), CombCellEq st W absPreS2Cells[j])
    (s2 : BitVec 19) (z29 sgn : Bool)
    (h2159 : W.getD 2159 .x = Bit4.ofBool sgn)
    (h3741 : W.getD 3741 .x = Bit4.ofBool z29)
    (hs2 : wireBitsEq W (dpArg0Wires.extract 29 48) s2)
    (h6765 : W.getD 6765 .x = Bit4.ofBool (!(s2.getLsbD 1) && !(s2.getLsbD 0))) :
    let a := if sgn then (if z29 then -s2 else ~~~s2) else s2
    wireBitsEq W (absPreWires.extract 29 48) (a ^^^ 0x20000#19 ^^^ (s2 &&& 0x01000#19)) ∧
    W.getD 6871 .x = Bit4.ofBool (s2.extractLsb' 14 5 == 0#5) ∧
    W.getD 6776 .x = Bit4.ofBool (s2.extractLsb' 0 14 == 0#14) ∧
    W.getD 6870 .x = Bit4.ofBool (s2 == 0#19) ∧
    W.getD 6784 .x = Bit4.ofBool (z29 && (s2 == 0#19)) ∧
    W.getD 3740 .x = Bit4.ofBool (s2.extractLsb' 0 3 == 0#3) := by
  dsimp only
  unpack_wire_bits
  unroll_cone_2state hCells
  reduce_bit_goals
  clear_netlist_hyps
  bv_decide

private theorem absPreS3b_core (st : CircuitState) (W : Array Bit4)
    (hCells : ∀ (j : Nat) (hj : j < absPreS3bCells.size), CombCellEq st W absPreS3bCells[j])
    (s3 : BitVec 16) (z29 z29_42 z43_47 : Bool)
    (h3741 : W.getD 3741 .x = Bit4.ofBool z29)
    (h6776 : W.getD 6776 .x = Bit4.ofBool z29_42)
    (h6871 : W.getD 6871 .x = Bit4.ofBool z43_47)
    (h6870 : W.getD 6870 .x = Bit4.ofBool (z29_42 && z43_47))
    (h6784 : W.getD 6784 .x = Bit4.ofBool (z29 && z29_42 && z43_47))
    (hs3 : wireBitsEq W (dpArg0Wires.extract 48 64) s3)
    (h6788 : W.getD 6788 .x = Bit4.ofBool (!(s3.getLsbD 3) && !(s3.getLsbD 4)))
    (h6876 : W.getD 6876 .x = Bit4.ofBool (!(s3.getLsbD 10) && !(s3.getLsbD 8) && !(s3.getLsbD 9)))
    (h6790 : W.getD 6790 .x = Bit4.ofBool (s3.extractLsb' 0 8 == 0#8))
    (h6794 : W.getD 6794 .x = Bit4.ofBool (s3.extractLsb' 0 12 == 0#12))
    (h6796 : W.getD 6796 .x = Bit4.ofBool (z29 && z29_42 && z43_47 && (s3.extractLsb' 0 14 == 0#14)))
    (h6781 : W.getD 6781 .x = Bit4.ofBool (!(s3.getLsbD 0) && z43_47 && z29 && z29_42))
    (h2314 : W.getD 2314 .x = Bit4.ofBool
      (s3.getLsbD 9 != (s3.getLsbD 15 && !(!(s3.getLsbD 8) && z29 && (s3.extractLsb' 0 8 == 0#8) && (z29_42 && z43_47)))))
    (h2296 : W.getD 2296 .x = Bit4.ofBool
      (s3.getLsbD 15 && !(s3.getLsbD 14) && (z29 && z29_42 && z43_47 && (s3.extractLsb' 0 14 == 0#14)))) :
    wireBitsEq W (absPreWires.extract 48 64)
      (if s3.getLsbD 15 then (if (z29 && z29_42 && z43_47) then -s3 else ~~~s3) else s3) := by
  unpack_wire_bits
  unroll_cone_2state hCells
  reduce_bit_goals
  clear_netlist_hyps
  bv_decide

private theorem hiZeroA_core (st : CircuitState) (W : Array Bit4)
    (hCells : ∀ (j : Nat) (hj : j < hiZeroACells.size), CombCellEq st W hiZeroACells[j])
    (hi : BitVec 48)
    (hhi : wireBitsEq W (dpArg0Wires.extract 15 63) hi)
    (h6765 : W.getD 6765 .x = Bit4.ofBool (!(hi.getLsbD 15) && !(hi.getLsbD 14)))
    (h6788 : W.getD 6788 .x = Bit4.ofBool (!(hi.getLsbD 36) && !(hi.getLsbD 37))) :
    W.getD 3793 .x = Bit4.ofBool ((hi &&& 0x40f6007fd803#48) == 0#48) := by
  unpack_wire_bits
  unroll_cone_2state hCells
  reduce_bit_goals
  clear_netlist_hyps
  bv_decide

private theorem hiZeroB_core (st : CircuitState) (W : Array Bit4)
    (hCells : ∀ (j : Nat) (hj : j < hiZeroBCells.size), CombCellEq st W hiZeroBCells[j])
    (hi : BitVec 48)
    (hhi : wireBitsEq W (dpArg0Wires.extract 15 63) hi)
    (h6876 : W.getD 6876 .x = Bit4.ofBool (!(hi.getLsbD 43) && !(hi.getLsbD 41) && !(hi.getLsbD 42)))
    (h2828 : W.getD 2828 .x = Bit4.ofBool (!(hi.getLsbD 47)))
    (h2832 : W.getD 2832 .x = Bit4.ofBool (!(hi.getLsbD 45)))
    (h2858 : W.getD 2858 .x = Bit4.ofBool (!(hi.getLsbD 32)))
    (h8014 : W.getD 8014 .x = Bit4.ofBool (!(hi.getLsbD 13) && !(hi.getLsbD 40))) :
    W.getD 3794 .x = Bit4.ofBool ((hi &&& 0xbf09ff8027fc#48) == 0#48) := by
  unpack_wire_bits
  unroll_cone_2state hCells
  reduce_bit_goals
  clear_netlist_hyps
  bv_decide

private theorem absPre_slices_eq (arg0 : BitVec 64) :
    let absA := if arg0.getLsbD 63 then -arg0 else arg0
    let pre := absPreVal arg0 absA
    let s0 := arg0.extractLsb' 0 17
    let s1 := arg0.extractLsb' 17 12
    let s2 := arg0.extractLsb' 29 19
    let s3 := arg0.extractLsb' 48 16
    let z17 := (s0 == 0#17)
    let z29 := (z17 && (s1 == 0#12))
    let z29_42 := (s2.extractLsb' 0 14 == 0#14)
    let z43_47 := (s2.extractLsb' 14 5 == 0#5)
    pre.extractLsb' 0 17 = ((if arg0.getLsbD 63 then -s0 else s0) ^^^ 0x10000#17 ^^^ (s0 &&& 0x07026#17)) ∧
    pre.extractLsb' 17 12 = ((if arg0.getLsbD 63 then (if z17 then -s1 else ~~~s1) else s1) ^^^ 0xD08#12) ∧
    pre.extractLsb' 29 19 = ((if arg0.getLsbD 63 then (if z29 then -s2 else ~~~s2) else s2) ^^^ 0x20000#19 ^^^ (s2 &&& 0x01000#19)) ∧
    pre.extractLsb' 48 16 = (if s3.getLsbD 15 then (if (z29 && z29_42 && z43_47) then -s3 else ~~~s3) else s3) ∧
    (s0.extractLsb' 0 11 == 0#11) = (arg0.extractLsb' 0 11 == 0#11) ∧
    (s2.extractLsb' 0 3 == 0#3) = (arg0.extractLsb' 29 3 == 0#3) ∧
    (z29 = (arg0.extractLsb' 0 29 == 0#29)) := by
  bv_decide

private theorem hiZero48_split_eq (hi : BitVec 48) :
    (((hi &&& 0x40f6007fd803#48) == 0#48) && ((hi &&& 0xbf09ff8027fc#48) == 0#48)) = (hi == 0#48) ∧
    (((hi &&& 0x40f6007fd803#48) == 0#48) = false → (hi == 0#48) = false) ∧
    ((!(hi.getLsbD 44) && (!(hi.getLsbD 43) && !(hi.getLsbD 41) && !(hi.getLsbD 42))) = false → (hi == 0#48) = false) := by
  bv_decide

/-- Unconditional equivalence of all 64 pre-gate `abs(arg0)` wires, `w3740`, `w3741`, `w5169`,
    `w3793 && w3794`, `w2456`, and `w2439` from `dpArg0Wires` alone (all 104 PCs). -/
theorem core_absPre_hiZero_equiv (st : CircuitState) (rst rx : Bool) (arg0 : BitVec 64)
    (ha0 : wireBitsEq (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs rst rx))) dpArg0Wires arg0) :
    let W := evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs rst rx))
    let absA := if arg0.getLsbD 63 then -arg0 else arg0
    let hi0 := (arg0.extractLsb' 15 48 == 0#48)
    wireBitsEq W absPreWires (absPreVal arg0 absA) ∧
    W.getD 3740 .x = Bit4.ofBool (arg0.extractLsb' 29 3 == 0#3) ∧
    W.getD 3741 .x = Bit4.ofBool (arg0.extractLsb' 0 29 == 0#29) ∧
    W.getD 5169 .x = Bit4.ofBool (arg0.extractLsb' 0 11 == 0#11) ∧
    Bit4.and (W.getD 3793 .x) (W.getD 3794 .x) = Bit4.ofBool hi0 ∧
    W.getD 2456 .x = Bit4.ofBool (!(arg0.getLsbD 63) && !hi0) ∧
    W.getD 2439 .x = Bit4.lut4 0x8f00 (Bit4.ofBool hi0) .one (W.getD 2350 .x) (W.getD 3648 .x) := by
  intro W absA hi0
  have hBr := checkConeCells_sound serviceNetlist divBridgeIndices divBridgeCells
    serviceNetlist_ssa divBridgeValid st (seedAll serviceNetlist st (svcInputs rst rx)) (seedAll_size _ _ _)
  have hC0 := checkConeCells_sound serviceNetlist absPreS0Indices absPreS0Cells
    serviceNetlist_ssa absPreS0Valid st (seedAll serviceNetlist st (svcInputs rst rx)) (seedAll_size _ _ _)
  have hC1 := checkConeCells_sound serviceNetlist absPreS1Indices absPreS1Cells
    serviceNetlist_ssa absPreS1Valid st (seedAll serviceNetlist st (svcInputs rst rx)) (seedAll_size _ _ _)
  have hC2 := checkConeCells_sound serviceNetlist absPreS2Indices absPreS2Cells
    serviceNetlist_ssa absPreS2Valid st (seedAll serviceNetlist st (svcInputs rst rx)) (seedAll_size _ _ _)
  have hC3a := checkConeCells_sound serviceNetlist divS3aIndices divS3aCells
    serviceNetlist_ssa divS3aValid st (seedAll serviceNetlist st (svcInputs rst rx)) (seedAll_size _ _ _)
  have hC3b := checkConeCells_sound serviceNetlist absPreS3bIndices absPreS3bCells
    serviceNetlist_ssa absPreS3bValid st (seedAll serviceNetlist st (svcInputs rst rx)) (seedAll_size _ _ _)
  have hHA := checkConeCells_sound serviceNetlist hiZeroAIndices hiZeroACells
    serviceNetlist_ssa hiZeroAValid st (seedAll serviceNetlist st (svcInputs rst rx)) (seedAll_size _ _ _)
  have hHB := checkConeCells_sound serviceNetlist hiZeroBIndices hiZeroBCells
    serviceNetlist_ssa hiZeroBValid st (seedAll serviceNetlist st (svcInputs rst rx)) (seedAll_size _ _ _)
  have hAux := checkConeCells_sound serviceNetlist hiZeroAuxIndices hiZeroAuxCells
    serviceNetlist_ssa hiZeroAuxValid st (seedAll serviceNetlist st (svcInputs rst rx)) (seedAll_size _ _ _)
  have hBit : ∀ i (hi : i < 64), W.getD (dpArg0Wires.getD i 0) .x = Bit4.ofBool (arg0.getLsbD i) := ha0
  have h672 : W.getD 672 .x = Bit4.ofBool (arg0.getLsbD 8) := by
    have hw : dpArg0Wires.getD 8 0 = 672 := by decide
    rw [← hw]; exact hBit 8 (by omega)
  have h669 : W.getD 669 .x = Bit4.ofBool (arg0.getLsbD 9) := by
    have hw : dpArg0Wires.getD 9 0 = 669 := by decide
    rw [← hw]; exact hBit 9 (by omega)
  have h612 : W.getD 612 .x = Bit4.ofBool (arg0.getLsbD 28) := by
    have hw : dpArg0Wires.getD 28 0 = 612 := by decide
    rw [← hw]; exact hBit 28 (by omega)
  have h609 : W.getD 609 .x = Bit4.ofBool (arg0.getLsbD 29) := by
    have hw : dpArg0Wires.getD 29 0 = 609 := by decide
    rw [← hw]; exact hBit 29 (by omega)
  have h606 : W.getD 606 .x = Bit4.ofBool (arg0.getLsbD 30) := by
    have hw : dpArg0Wires.getD 30 0 = 606 := by decide
    rw [← hw]; exact hBit 30 (by omega)
  have h5091 : W.getD 5091 .x = Bit4.ofBool (arg0.getLsbD 47) := by
    have hw : dpArg0Wires.getD 47 0 = 5091 := by decide
    rw [← hw]; exact hBit 47 (by omega)
  have h5072 : W.getD 5072 .x = Bit4.ofBool (arg0.getLsbD 48) := by
    have hw : dpArg0Wires.getD 48 0 = 5072 := by decide
    rw [← hw]; exact hBit 48 (by omega)
  have h5092 : W.getD 5092 .x = Bit4.ofBool (arg0.getLsbD 51) := by
    have hw : dpArg0Wires.getD 51 0 = 5092 := by decide
    rw [← hw]; exact hBit 51 (by omega)
  have h5094 : W.getD 5094 .x = Bit4.ofBool (arg0.getLsbD 52) := by
    have hw : dpArg0Wires.getD 52 0 = 5094 := by decide
    rw [← hw]; exact hBit 52 (by omega)
  have h4963 : W.getD 4963 .x = Bit4.ofBool (arg0.getLsbD 55) := by
    have hw : dpArg0Wires.getD 55 0 = 4963 := by decide
    rw [← hw]; exact hBit 55 (by omega)
  have h4962 : W.getD 4962 .x = Bit4.ofBool (arg0.getLsbD 56) := by
    have hw : dpArg0Wires.getD 56 0 = 4962 := by decide
    rw [← hw]; exact hBit 56 (by omega)
  have h4964 : W.getD 4964 .x = Bit4.ofBool (arg0.getLsbD 57) := by
    have hw : dpArg0Wires.getD 57 0 = 4964 := by decide
    rw [← hw]; exact hBit 57 (by omega)
  have h4965 : W.getD 4965 .x = Bit4.ofBool (arg0.getLsbD 58) := by
    have hw : dpArg0Wires.getD 58 0 = 4965 := by decide
    rw [← hw]; exact hBit 58 (by omega)
  have h4961 : W.getD 4961 .x = Bit4.ofBool (arg0.getLsbD 59) := by
    have hw : dpArg0Wires.getD 59 0 = 4961 := by decide
    rw [← hw]; exact hBit 59 (by omega)
  have h3684 : W.getD 3684 .x = Bit4.ofBool (arg0.getLsbD 60) := by
    have hw : dpArg0Wires.getD 60 0 = 3684 := by decide
    rw [← hw]; exact hBit 60 (by omega)
  have h5009 : W.getD 5009 .x = Bit4.ofBool (arg0.getLsbD 62) := by
    have hw : dpArg0Wires.getD 62 0 = 5009 := by decide
    rw [← hw]; exact hBit 62 (by omega)
  have h2159 : W.getD 2159 .x = Bit4.ofBool (arg0.getLsbD 63) := by
    have hw : dpArg0Wires.getD 63 0 = 2159 := by decide
    rw [← hw]; exact hBit 63 (by omega)
  have hPre := divBridge_pre_core st W hBr
    (arg0.getLsbD 8) (arg0.getLsbD 9) (arg0.getLsbD 29) (arg0.getLsbD 30)
    (arg0.getLsbD 51) (arg0.getLsbD 52) (arg0.getLsbD 56) (arg0.getLsbD 57) (arg0.getLsbD 58)
    h672 h669 h609 h606 h5092 h5094 h4962 h4964 h4965
  have hSl := abs64_slice_spec arg0
  have hPsl := absPre_slices_eq arg0
  dsimp only at hSl hPsl
  have ha0Slice : ∀ lo len (h : lo + len ≤ 64), wireBitsEq W (dpArg0Wires.extract lo (lo + len)) (arg0.extractLsb' lo len) := by
    intro lo len h k hk
    exact eq_of_ofDual_le (wireBitsDual_slice (wireBitsDual_of_eq ha0) lo len h k hk)
  have h0 := absPreS0_core st W hC0 (arg0.extractLsb' 0 17) (arg0.getLsbD 63) h2159 (ha0Slice 0 17 (by omega))
    (by simpa [BitVec.getLsbD_extractLsb'] using hPre.1)
  have h1 := absPreS1_core st W hC1 (arg0.extractLsb' 17 12) (arg0.extractLsb' 0 17 == 0#17) (arg0.getLsbD 63)
    h2159 h0.2.1 (ha0Slice 17 12 (by omega))
  have h2 := absPreS2_core st W hC2 (arg0.extractLsb' 29 19)
    ((arg0.extractLsb' 0 17 == 0#17) && (arg0.extractLsb' 17 12 == 0#12)) (arg0.getLsbD 63)
    h2159 h1.2 (ha0Slice 29 19 (by omega))
    (by simpa [BitVec.getLsbD_extractLsb'] using hPre.2.1)
  have h3a := divS3a_core st W hC3a (arg0.extractLsb' 48 16)
    ((arg0.extractLsb' 0 17 == 0#17) && (arg0.extractLsb' 17 12 == 0#12))
    ((arg0.extractLsb' 29 19).extractLsb' 0 14 == 0#14)
    ((arg0.extractLsb' 29 19).extractLsb' 14 5 == 0#5)
    h1.2 h2.2.2.1 h2.2.1 (ha0Slice 48 16 (by omega))
    (by simpa [BitVec.getLsbD_extractLsb'] using hPre.2.2.1)
    (by simpa [BitVec.getLsbD_extractLsb'] using hPre.2.2.2)
  have h6870' : W.getD 6870 .x = Bit4.ofBool
      (((arg0.extractLsb' 29 19).extractLsb' 0 14 == 0#14) && ((arg0.extractLsb' 29 19).extractLsb' 14 5 == 0#5)) := by
    rw [h2.2.2.2.1, hSl.2.2.2.2.1]
  have h6784' : W.getD 6784 .x = Bit4.ofBool
      (((arg0.extractLsb' 0 17 == 0#17) && (arg0.extractLsb' 17 12 == 0#12)) &&
       ((arg0.extractLsb' 29 19).extractLsb' 0 14 == 0#14) &&
       ((arg0.extractLsb' 29 19).extractLsb' 14 5 == 0#5)) := by
    rw [h2.2.2.2.2.1, hSl.2.2.2.2.1]; simp only [Bool.and_assoc]
  have hPost := divBridge_post_core st W hBr
    (arg0.getLsbD 47) (arg0.getLsbD 48) (arg0.getLsbD 56) (arg0.getLsbD 57) (arg0.getLsbD 62) (arg0.getLsbD 63)
    ((arg0.extractLsb' 0 17 == 0#17) && (arg0.extractLsb' 17 12 == 0#12))
    ((arg0.extractLsb' 29 19).extractLsb' 0 14 == 0#14)
    ((arg0.extractLsb' 29 19).extractLsb' 14 5 == 0#5)
    (((arg0.extractLsb' 29 19).extractLsb' 0 14 == 0#14) && ((arg0.extractLsb' 29 19).extractLsb' 14 5 == 0#5))
    ((arg0.extractLsb' 48 16).extractLsb' 0 8 == 0#8)
    (((arg0.extractLsb' 0 17 == 0#17) && (arg0.extractLsb' 17 12 == 0#12)) &&
     ((arg0.extractLsb' 29 19).extractLsb' 0 14 == 0#14) &&
     ((arg0.extractLsb' 29 19).extractLsb' 14 5 == 0#5) &&
     ((arg0.extractLsb' 48 16).extractLsb' 0 14 == 0#14))
    hSl.2.2.2.2.2 h5091 h5072 h4962 h4964 h5009 h2159 h1.2 h2.2.2.1 h2.2.1 h6870' h3a.1 h3a.2.2
  have h3b := absPreS3b_core st W hC3b (arg0.extractLsb' 48 16)
    ((arg0.extractLsb' 0 17 == 0#17) && (arg0.extractLsb' 17 12 == 0#12))
    ((arg0.extractLsb' 29 19).extractLsb' 0 14 == 0#14)
    ((arg0.extractLsb' 29 19).extractLsb' 14 5 == 0#5)
    h1.2 h2.2.2.1 h2.2.1 h6870' h6784' (ha0Slice 48 16 (by omega))
    (by simpa [BitVec.getLsbD_extractLsb'] using hPre.2.2.1)
    (by simpa [BitVec.getLsbD_extractLsb'] using hPre.2.2.2)
    h3a.1 h3a.2.1 h3a.2.2
    (by simpa [BitVec.getLsbD_extractLsb'] using hPost.1)
    (by simpa [BitVec.getLsbD_extractLsb'] using hPost.2.1)
    (by simpa [BitVec.getLsbD_extractLsb'] using hPost.2.2)
  -- Prove `Bit4.and W[3793] W[3794] = Bit4.ofBool hi0`
  have hhiA := hiZeroA_core st W hHA (arg0.extractLsb' 15 48) (ha0Slice 15 48 (by omega))
    (by simpa [BitVec.getLsbD_extractLsb'] using hPre.2.1)
    (by simpa [BitVec.getLsbD_extractLsb'] using hPre.2.2.1)
  have hAnd3793 : Bit4.and (W.getD 3793 .x) (W.getD 3794 .x) = Bit4.ofBool hi0 := by
    have hSp := hiZero48_split_eq (arg0.extractLsb' 15 48)
    have c6939 : W.getD 6939 .x = Bit4.lut2 0x4 (W.getD 4961 .x) (W.getD 6876 .x) := hAux 8 (by decide)
    have c8000 : W.getD 8000 .x = Bit4.lut4 0x8000 (W.getD 6935 .x) (W.getD 6788 .x) (W.getD 6764 .x) (W.getD 6936 .x) := hAux 9 (by decide)
    have c3793 : W.getD 3793 .x = Bit4.lut4 0x8000 (W.getD 7999 .x) (W.getD 6769 .x) (W.getD 6872 .x) (W.getD 8000 .x) := hAux 10 (by decide)
    have c8001 : W.getD 8001 .x = Bit4.lut4 0x8000 (W.getD 6939 .x) (W.getD 6937 .x) (W.getD 8005 .x) (W.getD 8006 .x) := hAux 11 (by decide)
    have c3794 : W.getD 3794 .x = Bit4.lut4 0x8000 (W.getD 8001 .x) (W.getD 6868 .x) (W.getD 6759 .x) (W.getD 6869 .x) := hAux 12 (by decide)
    cases hA : ((arg0.extractLsb' 15 48 &&& 0x40f6007fd803#48) == 0#48)
    · rw [hhiA, hA]; dsimp only [hi0]; rw [hSp.2.1 hA]; rfl
    · have h3793_1 : W.getD 3793 .x = .one := by rw [hhiA, hA]; rfl
      have h8000_1 : W.getD 8000 .x = .one := (lut4_0x8000_eq_one_all _ _ _ _ (c3793.symm.trans h3793_1)).2.2.2
      have h6788_1 : W.getD 6788 .x = .one := (lut4_0x8000_eq_one_all _ _ _ _ (c8000.symm.trans h8000_1)).2.1
      have c1562 : W.getD 1562 .x = Bit4.lut2 0x8 (W.getD 2824 .x) (W.getD 2825 .x) := hBr 7 (by decide)
      have c6788 : W.getD 6788 .x = Bit4.lut4 0x8000 (W.getD 2824 .x) (W.getD 2825 .x) (W.getD 2850 .x) (W.getD 2848 .x) := hBr 9 (by decide)
      have h2824_25 := lut4_0x8000_eq_one_all _ _ _ _ (c6788.symm.trans h6788_1)
      have h1562_1 : W.getD 1562 .x = .one := by rw [c1562, h2824_25.1, h2824_25.2.1]; rfl
      have h6939_val : W.getD 6939 .x = Bit4.ofBool
          (!(arg0.getLsbD 59) && (!(arg0.getLsbD 58) && !(arg0.getLsbD 56) && !(arg0.getLsbD 57))) := by
        rw [c6939, h4961, hPre.2.2.2]
        cases arg0.getLsbD 59 <;> cases arg0.getLsbD 58 <;> cases arg0.getLsbD 56 <;> cases arg0.getLsbD 57 <;> rfl
      cases hB9 : (!(arg0.getLsbD 59) && (!(arg0.getLsbD 58) && !(arg0.getLsbD 56) && !(arg0.getLsbD 57)))
      · have h6939_0 : W.getD 6939 .x = .zero := by rw [h6939_val, hB9]; rfl
        have h8001_0 : W.getD 8001 .x = .zero := by rw [c8001, h6939_0]; exact lut4_0x8000_zero_a _ _ _
        have h3794_0 : W.getD 3794 .x = .zero := by rw [c3794, h8001_0]; exact lut4_0x8000_zero_a _ _ _
        rw [h3793_1, h3794_0]
        have hB9' : (!((arg0.extractLsb' 15 48).getLsbD 44) &&
            (!((arg0.extractLsb' 15 48).getLsbD 43) && !((arg0.extractLsb' 15 48).getLsbD 41) &&
             !((arg0.extractLsb' 15 48).getLsbD 42))) = false := by
          simpa [BitVec.getLsbD_extractLsb'] using hB9
        dsimp only [hi0]; rw [hSp.2.2 hB9']; rfl
      · have h6939_1 : W.getD 6939 .x = .one := by rw [h6939_val, hB9]; rfl
        have h6876_1 : W.getD 6876 .x = .one := lut2_0x4_eq_one _ _ (c6939.symm.trans h6939_1)
        have c6876 : W.getD 6876 .x = Bit4.lut4 0x8000 (W.getD 1558 .x) (W.getD 2836 .x) (W.getD 2840 .x) (W.getD 2838 .x) := hBr 16 (by decide)
        have h1558_1 : W.getD 1558 .x = .one := (lut4_0x8000_eq_one_all _ _ _ _ (c6876.symm.trans h6876_1)).1
        have c2828 : W.getD 2828 .x = Bit4.lut3 0xb0 (W.getD 1560 .x) (W.getD 1722 .x) (W.getD 2829 .x) := hAux 0 (by decide)
        have c2832 : W.getD 2832 .x = Bit4.lut3 0xb0 (W.getD 1560 .x) (W.getD 1726 .x) (W.getD 2833 .x) := hAux 1 (by decide)
        have c2858 : W.getD 2858 .x = Bit4.lut3 0xb0 (W.getD 1560 .x) (W.getD 1748 .x) (W.getD 2859 .x) := hAux 2 (by decide)
        have c5009 : W.getD 5009 .x = Bit4.lut4 0x75ff (W.getD 1558 .x) (W.getD 1560 .x) (W.getD 1722 .x) (W.getD 2829 .x) := hAux 3 (by decide)
        have c4963 : W.getD 4963 .x = Bit4.lut4 0x75ff (W.getD 1558 .x) (W.getD 1560 .x) (W.getD 1736 .x) (W.getD 2843 .x) := hAux 4 (by decide)
        have c3684 : W.getD 3684 .x = Bit4.lut4 0x75ff (W.getD 1558 .x) (W.getD 1560 .x) (W.getD 1726 .x) (W.getD 2833 .x) := hAux 5 (by decide)
        have c5091 : W.getD 5091 .x = Bit4.lut4 0x75ff (W.getD 1562 .x) (W.getD 1560 .x) (W.getD 1748 .x) (W.getD 2859 .x) := hAux 6 (by decide)
        have c8014 : W.getD 8014 .x = Bit4.lut4 0x4500 (W.getD 612 .x) (W.getD 1560 .x) (W.getD 1736 .x) (W.getD 2843 .x) := hAux 7 (by decide)
        have h2828 : W.getD 2828 .x = Bit4.ofBool (!(arg0.getLsbD 62)) := by
          apply not_and_one_eq_ofBool; rw [← h1558_1, c2828, ← lut4_0x75ff_eq_nand_0xb0, ← c5009, h5009]
        have h2832 : W.getD 2832 .x = Bit4.ofBool (!(arg0.getLsbD 60)) := by
          apply not_and_one_eq_ofBool; rw [← h1558_1, c2832, ← lut4_0x75ff_eq_nand_0xb0, ← c3684, h3684]
        have h2858 : W.getD 2858 .x = Bit4.ofBool (!(arg0.getLsbD 47)) := by
          apply not_and_one_eq_ofBool; rw [← h1562_1, c2858, ← lut4_0x75ff_eq_nand_0xb0, ← c5091, h5091]
        have h8014 : W.getD 8014 .x = Bit4.ofBool (!(arg0.getLsbD 28) && !(arg0.getLsbD 55)) := by
          have hb55 : Bit4.lut3 0xb0 (W.getD 1560 .x) (W.getD 1736 .x) (W.getD 2843 .x) = Bit4.ofBool (!(arg0.getLsbD 55)) := by
            apply not_and_one_eq_ofBool; rw [← h1558_1, ← lut4_0x75ff_eq_nand_0xb0, ← c4963, h4963]
          rw [c8014, lut4_0x4500_eq, h612, hb55]
          cases arg0.getLsbD 28 <;> cases arg0.getLsbD 55 <;> rfl
        have hhiB := hiZeroB_core st W hHB (arg0.extractLsb' 15 48) (ha0Slice 15 48 (by omega))
          (by simpa [BitVec.getLsbD_extractLsb'] using hPre.2.2.2)
          (by simpa [BitVec.getLsbD_extractLsb'] using h2828)
          (by simpa [BitVec.getLsbD_extractLsb'] using h2832)
          (by simpa [BitVec.getLsbD_extractLsb'] using h2858)
          (by simpa [BitVec.getLsbD_extractLsb'] using h8014)
        rw [h3793_1, hhiB]
        have hEq := hSp.1
        rw [hA, Bool.true_and] at hEq
        dsimp only [hi0]; rw [← hEq]
        cases ((arg0.extractLsb' 15 48 &&& 0xbf09ff8027fc#48) == 0#48) <;> rfl
  have c2439 : W.getD 2439 .x = Bit4.lut4 0x8f00 (W.getD 3793 .x) (W.getD 3794 .x) (W.getD 2350 .x) (W.getD 3648 .x) := hAux 13 (by decide)
  have c2456 : W.getD 2456 .x = Bit4.lut3 0x7 (W.getD 3794 .x) (W.getD 3793 .x) (W.getD 2159 .x) := hAux 14 (by decide)
  refine ⟨?_, ?_, ?_, ?_, hAnd3793, ?_, ?_⟩
  · intro k hk
    have hsz : absPreWires.size = 64 := by decide
    have hExtGet : ∀ lo hi j, lo + j < hi → hi ≤ absPreWires.size →
        (absPreWires.extract lo hi).getD j 0 = absPreWires.getD (lo + j) 0 := by
      intro lo hi j hj hhi
      simp [Array.getD, Array.size_extract, Array.getElem_extract, show j < min hi absPreWires.size - lo by omega,
            show lo + j < absPreWires.size by omega]
    by_cases h17 : k < 17
    · have hq := h0.1 k h17
      rw [hExtGet 0 17 k (by omega) (by omega), Nat.zero_add] at hq
      rw [hq, ← hPsl.1]; simp [absA, h17]
    · by_cases h29 : k < 29
      · have hq := h1.1 (k - 17) (by omega)
        rw [hExtGet 17 29 (k - 17) (by omega) (by omega), show 17 + (k - 17) = k by omega] at hq
        rw [hq, ← hPsl.2.1]; simp [absA, show k - 17 < 12 by omega, show 17 + (k - 17) = k by omega]
      · by_cases h48 : k < 48
        · have hq := h2.1 (k - 29) (by omega)
          rw [hExtGet 29 48 (k - 29) (by omega) (by omega), show 29 + (k - 29) = k by omega] at hq
          rw [hq, ← hPsl.2.2.1]; simp [absA, show k - 29 < 19 by omega, show 29 + (k - 29) = k by omega]
        · have hq := h3b (k - 48) (by omega)
          rw [hExtGet 48 64 (k - 48) (by omega) (by omega), show 48 + (k - 48) = k by omega] at hq
          rw [hq, ← hPsl.2.2.2.1]; simp [absA, show k - 48 < 16 by omega, show 48 + (k - 48) = k by omega]
  · rw [h2.2.2.2.2.2, hPsl.2.2.2.2.2.1]
  · rw [h1.2, hPsl.2.2.2.2.2.2]
  · rw [h0.2.2, hPsl.2.2.2.2.1]
  · rw [c2456, lut3_0x7_and_factor, h2159, hAnd3793]
    cases arg0.getLsbD 63 <;> cases hi0 <;> rfl
  · rw [c2439, lut4_0x8f00_and_factor, hAnd3793]

end Stories260k.Proof.CoreDatapathAbs
