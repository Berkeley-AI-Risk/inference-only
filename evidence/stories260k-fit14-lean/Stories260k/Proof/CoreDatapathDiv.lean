/-
  Divider operand loading (`div_divisor_d`, `div_dividend_d`, `div_zero`, `div_sign`)
  combinational equivalence for `stories260k_core`.
-/

import Stories260k.Proof.CoreDatapathMux

namespace Stories260k.Proof.CoreDatapathDiv

open Stories260k Stories260k.Primitives Stories260k.Netlist Stories260k.Generated.Service
open Stories260k.Proof.ConeEngine Stories260k.Proof.ArithCommon
open Stories260k.Proof.CoreControlCones Stories260k.Proof.CoreControl
open Stories260k.Proof.CoreDatapathCones Stories260k.Proof.CoreDatapathMux

private theorem divDivisLoad_core (st : CircuitState) (W : Array Bit4)
    (hCells : ∀ (j : Nat) (hj : j < divDivisLoadConeCells.size), CombCellEq st W divDivisLoadConeCells[j])
    (pc : BitVec 8) (hdiv : isDivPc pc = true) (arg1 : BitVec 64)
    (hconst : !(pc == 8#8 || pc == 52#8 || pc == 65#8 || pc == 82#8 || pc == 96#8) = true →
      arg1.getLsbD 31 = false ∧ arg1.extractLsb' 47 17 = 0#17)
    (hsext : (pc == 8#8 || pc == 52#8 || pc == 65#8 || pc == 96#8) = true →
      arg1.extractLsb' 47 17 = if arg1.getLsbD 63 then 0x1FFFF#17 else 0#17)
    (h7 : W.getD 7 .x = Bit4.ofBool true)
    (h6220 : W.getD 6220 .x = Bit4.ofBool true)
    (hpcW : wireBitsEq W ctrlPcWires pc)
    (ha1 : wireBitsEq W dpArg1Wires arg1)
    (hDenS : ofDual (arg1.getLsbD 63) (pc == 8#8 || pc == 65#8 || pc == 96#8) ≤ W.getD 4369 .x)
    (hDen31 : ofDual (arg1.getLsbD 31) (pc == 8#8 || pc == 65#8 || pc == 96#8) ≤ W.getD 2976 .x)
    (hSumS : ofDual (arg1.getLsbD 63) (pc == 52#8) ≤ W.getD 3238 .x)
    (hSum31 : ofDual (arg1.getLsbD 31) (pc == 52#8) ≤ W.getD 4815 .x)
    (hA31 : ofDual (arg1.getLsbD 31) (pc == 82#8) ≤ W.getD 2970 .x)
    (hAHi : wireBitsDual W (aRdWires.extract 47 64) (arg1.extractLsb' 47 17) (pc == 82#8)) :
    wireBitsEq W dpDivDivisorDWires arg1 ∧ W.getD 6597 .x = Bit4.ofBool (arg1 == 0#64) := by
  unpack_wire_bits
  unroll_cone_3state hCells
  reduce_bit_goals
  clear_netlist_hyps
  bv_decide

def divBridgeIndices : Array Nat := #[2409, 2414, 2415, 2416, 2418, 2419, 2420, 2548, 2573, 2577, 2589, 2600, 2691, 2693, 2694, 2696, 2697, 2702, 2703, 2704, 2705, 2757, 3238, 3324, 3329, 3332, 3407, 3411]
def divBridgeCells : Array CombCell := #[
  .lut3 0xb0 2826 1560 1719 2827,
  .lut3 0xb0 2836 1560 1730 2837,
  .lut3 0xb0 2838 1560 1732 2839,
  .lut3 0xb0 2840 1560 1734 2841,
  .lut3 0xb0 2848 1560 1740 2849,
  .lut3 0xb0 2850 1560 1742 2851,
  .lut3 0xb0 2856 1560 1746 2857,
  .lut2 0x8 1562 2824 2825,
  .lut3 0x7f 672 1204 1205 1206,
  .lut4 0x8000 6788 2824 2825 2850 2848,
  .lut3 0x7f 609 1635 1636 1637,
  .lut4 0x4000 6751 669 1204 1205 1206,
  .lut4 0x75ff 2159 1558 1560 1719 2827,
  .lut4 0x75ff 4964 1558 1560 1732 2839,
  .lut4 0x75ff 4965 1558 1560 1730 2837,
  .lut4 0x75ff 4962 1558 1560 1734 2841,
  .lut4 0x8000 6876 1558 2836 2840 2838,
  .lut4 0x75ff 5091 1562 1560 1748 2859,
  .lut4 0x75ff 5072 1562 1560 1746 2857,
  .lut4 0x75ff 5092 1562 1560 1742 2851,
  .lut4 0x75ff 5094 1562 1560 1740 2849,
  .lut4 0x4000 6765 606 1635 1636 1637,
  .lut3 0x40 6794 4961 6876 6790,
  .lut4 0x8000 6781 2856 6871 3741 6776,
  .lut4 0x8000 6791 2840 3741 6790 6870,
  .lut4 0x8000 6796 6878 3741 6776 6794,
  .lut4 0x483f 2314 6791 1558 2838 2159,
  .lut3 0x10 2296 2826 5009 6796
]
theorem divBridgeValid : checkConeCells serviceNetlist divBridgeIndices divBridgeCells = true := by native_decide

private def divS0Indices : Array Nat := #[2601, 2602, 2617, 2740, 2770, 2840, 2841, 2842, 2843, 3051, 3052, 3053, 3054, 3055, 3186, 3189, 3190, 3191, 3192, 3193, 3194, 3195, 3196, 3197, 3198, 3247, 3258, 3565, 3566, 3567, 3568, 3569, 3570, 3894, 3895, 3896, 3897, 3898, 3899, 3900, 3901, 3902, 3903, 3904, 3905, 3906, 3907, 3908, 3909, 3910]
private def divS0Cells : Array CombCell := #[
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
  .lut3 0xd0 3796 6755 657 2159,
  .lut2 0x8 6471 6744 7,
  .lut2 0x8 6473 6745 7,
  .lut2 0x8 6479 6747 7,
  .lut2 0x8 6494 6752 7,
  .lut2 0x8 6496 6753 7,
  .lut2 0x8 6498 6754 7,
  .lut2 0x8 6469 696 6220,
  .lut4 0x3caa 6470 6471 693 3850 6220,
  .lut4 0x3caa 6472 6473 690 3846 6220,
  .lut4 0xf088 6474 7 6475 2501 6220,
  .lut4 0xf088 6476 7 6477 2496 6220,
  .lut4 0x3caa 6478 6479 681 4731 6220,
  .lut4 0xf088 6480 7 6481 2487 6220,
  .lut4 0xf088 6482 7 6483 2481 6220,
  .lut4 0xf088 6484 7 6485 2470 6220,
  .lut4 0xf088 6486 7 6487 5233 6220,
  .lut4 0xf088 6488 7 6489 5234 6220,
  .lut4 0xf088 6490 7 6491 6492 6220,
  .lut4 0x3caa 6493 6494 660 3800 6220,
  .lut4 0x3caa 6495 6496 657 3797 6220,
  .lut4 0x3caa 6497 6498 654 3796 6220,
  .lut4 0xf088 6499 7 6500 2433 6220,
  .lut4 0xf88 6501 7 6502 2430 6220
]
private theorem divS0Valid : checkConeCells serviceNetlist divS0Indices divS0Cells = true := by native_decide

private def divS1Indices : Array Nat := #[2613, 2769, 2773, 3058, 3248, 3249, 3250, 3251, 3252, 3253, 3254, 3255, 3256, 3257, 3301, 3302, 3303, 3304, 3305, 3337, 3338, 3339, 3911, 3912, 3913, 4097, 4098, 4099, 4100, 4101, 4102, 4103, 4104, 4105]
private def divS1Cells : Array CombCell := #[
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
  .lut4 0xf807 2418 639 2159 6758 636,
  .lut4 0xf088 6503 7 6504 2424 6220,
  .lut4 0xf088 6505 7 6506 2422 6220,
  .lut4 0xf088 6511 7 6512 2416 6220,
  .lut4 0x8f88 6507 2420 6220 6431 6508,
  .lut4 0x2f22 6509 6220 2418 6431 6510,
  .lut4 0x8f88 6513 2414 6220 6431 6514,
  .lut4 0x8f88 6515 2412 6220 6431 6516,
  .lut4 0x8f88 6517 2410 6220 6431 6518,
  .lut4 0x2f22 6519 6220 2408 6431 6520,
  .lut4 0x8f88 6521 2406 6220 6431 6522,
  .lut4 0x2f22 6523 6220 2404 6431 6524,
  .lut4 0x2f22 6525 6220 2402 6431 6526
]
private theorem divS1Valid : checkConeCells serviceNetlist divS1Indices divS1Cells = true := by native_decide

private def divS2Indices : Array Nat := #[2744, 2752, 2755, 3035, 3036, 3044, 3046, 3047, 3048, 3180, 3183, 3184, 3244, 3245, 3246, 3307, 3308, 3309, 3310, 3311, 3312, 3313, 3314, 3315, 3316, 3317, 3318, 3319, 3320, 3321, 3322, 3323, 3333, 3334, 3335, 3391, 3392, 3393, 3394, 3395, 3396, 3412, 3413, 3414, 3914, 4096, 4106, 4107, 4108, 4109, 4110, 4111, 4112, 4113, 4114, 4115, 4116, 4117, 4118, 4119, 4120, 4121, 4122, 4123]
private def divS2Cells : Array CombCell := #[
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
  .lut3 0xb4 2359 6773 2159 576,
  .lut3 0x40 6552 6220 7 7216,
  .lut4 0xbeaa 6551 6552 573 2355 6220,
  .lut4 0x8f88 6527 2400 6220 6431 6528,
  .lut4 0x8f88 6529 2397 6220 6431 6530,
  .lut4 0x8f88 6531 2392 6220 6431 6532,
  .lut4 0x8f88 6533 3742 6220 6431 6534,
  .lut4 0x8f88 6535 2384 6220 6431 6536,
  .lut4 0x8f88 6537 2380 6220 6431 6538,
  .lut4 0x8f88 6539 2376 6220 6431 6540,
  .lut4 0x8f88 6541 2372 6220 6431 6542,
  .lut4 0x8f88 6543 2368 6220 6431 6544,
  .lut4 0x8f88 6545 2363 6220 6431 6546,
  .lut4 0x8f88 6547 2361 6220 6431 6548,
  .lut4 0x8f88 6549 2359 6220 6431 6550,
  .lut4 0x8f88 6553 2353 6220 6431 6554,
  .lut4 0x8f88 6555 2351 6220 6431 6556,
  .lut4 0x8f88 6557 2348 6220 6431 6558,
  .lut4 0x8f88 6559 2341 6220 6431 6560,
  .lut4 0x2f22 6561 6220 2339 6431 6562,
  .lut4 0x8f88 6563 2334 6220 6431 6564
]
private theorem divS2Valid : checkConeCells serviceNetlist divS2Indices divS2Cells = true := by native_decide

def divS3aIndices : Array Nat := #[2848, 2852, 3111, 3238, 3243, 3332]
def divS3aCells : Array CombCell := #[
  .lut3 0x1 6874 1559 1567 4963,
  .lut2 0x1 6872 5072 1570,
  .lut4 0x4000 6790 1564 6788 6874 6872,
  .lut3 0x40 6794 4961 6876 6790,
  .lut3 0x10 6878 1554 3684 6871,
  .lut4 0x8000 6796 6878 3741 6776 6794
]
theorem divS3aValid : checkConeCells serviceNetlist divS3aIndices divS3aCells = true := by native_decide

private def divS3bIndices : Array Nat := #[2846, 2850, 2851, 2852, 3110, 3237, 3241, 3242, 3325, 3326, 3327, 3328, 3330, 3331, 3336, 3397, 3398, 3399, 3400, 3401, 3402, 3403, 3404, 3405, 3406, 3408, 3409, 3410, 3983, 4124, 4125, 4126, 4127, 4128, 4129, 4130, 4131, 4132, 4133, 4134, 4135, 4136, 4137, 4138, 4139]
private def divS3bCells : Array CombCell := #[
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
  .lut3 0xb4 2304 6796 2159 5009,
  .lut4 0xac00 7336 2159 6347 6220 7,
  .lut4 0x8f88 6565 2332 6220 6431 6566,
  .lut4 0x8f88 6567 2330 6220 6431 6568,
  .lut4 0x8f88 6569 2328 6220 6431 6570,
  .lut4 0x8f88 6571 2326 6220 6431 6572,
  .lut4 0x8f88 6573 2324 6220 6431 6574,
  .lut4 0x8f88 6575 2322 6220 6431 6576,
  .lut4 0x8f88 6577 2320 6220 6431 6578,
  .lut4 0x8f88 6579 2318 6220 6431 6580,
  .lut4 0x8f88 6581 2316 6220 6431 6582,
  .lut4 0x8f88 6583 2314 6220 6431 6584,
  .lut4 0x8f88 6585 2312 6220 6431 6586,
  .lut4 0x8f88 6587 2310 6220 6431 6588,
  .lut4 0x8f88 6589 2308 6220 6431 6590,
  .lut4 0x8f88 6591 2306 6220 6431 6592,
  .lut4 0x8f88 6593 2304 6220 6431 6594,
  .lut4 0x8f88 6595 6220 2296 6431 6596
]
private theorem divS3bValid : checkConeCells serviceNetlist divS3bIndices divS3bCells = true := by native_decide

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

private theorem lut4_0x4000_of_lut3_0x7f :
    ∀ (a b c : Bit4) (bx by_ : Bool),
      Bit4.lut3 0x7f a b c = Bit4.ofBool by_ →
      Bit4.lut4 0x4000 (Bit4.ofBool bx) a b c = Bit4.ofBool (!bx && !by_) := by
  decide

theorem lut4_0x75ff_eq_nand_0xb0 :
    ∀ (e vx vy vz : Bit4),
      Bit4.lut4 0x75ff e vx vy vz = Bit4.not (Bit4.and e (Bit4.lut3 0xb0 vx vy vz)) := by
  decide

private theorem lut4_0x8000_6788_eq :
    ∀ (u v vx vy : Bit4) (b1 b2 : Bool),
      Bit4.not (Bit4.and (Bit4.lut2 0x8 u v) vx) = Bit4.ofBool b1 →
      Bit4.not (Bit4.and (Bit4.lut2 0x8 u v) vy) = Bit4.ofBool b2 →
      Bit4.lut4 0x8000 u v vx vy = Bit4.ofBool (!b1 && !b2) := by
  decide

private theorem lut4_0x8000_6876_eq :
    ∀ (e vx vy vz : Bit4) (b1 b2 b3 : Bool),
      Bit4.not (Bit4.and e vx) = Bit4.ofBool b1 →
      Bit4.not (Bit4.and e vy) = Bit4.ofBool b2 →
      Bit4.not (Bit4.and e vz) = Bit4.ofBool b3 →
      Bit4.lut4 0x8000 e vx vy vz = Bit4.ofBool (!b1 && !b2 && !b3) := by
  decide

private theorem lut4_0x8000_6781_eq :
    ∀ (e u v : Bit4) (a47 a48 z43 z0 z29 : Bool),
      (z43 = true → a47 = false) →
      Bit4.not (Bit4.and e u) = Bit4.ofBool a47 →
      Bit4.not (Bit4.and e v) = Bit4.ofBool a48 →
      Bit4.lut4 0x8000 v (Bit4.ofBool z43) (Bit4.ofBool z0) (Bit4.ofBool z29) =
        Bit4.ofBool (!a48 && z43 && z0 && z29) := by
  decide

private theorem lut4_0x483f_2314_eq (e u v w : Bit4) (a63 a57 a56 z0 z48 z29 : Bool)
    (h63 : Bit4.not (Bit4.and e u) = Bit4.ofBool a63)
    (h57 : Bit4.not (Bit4.and e v) = Bit4.ofBool a57)
    (h56 : Bit4.not (Bit4.and e w) = Bit4.ofBool a56) :
    Bit4.lut4 0x483f (Bit4.lut4 0x8000 w (Bit4.ofBool z0) (Bit4.ofBool z48) (Bit4.ofBool z29)) e v (Bit4.ofBool a63) =
      Bit4.ofBool (a57 != (a63 && !(!a56 && z0 && z48 && z29))) := by
  have hcheck : ∀ (e u v w : Bit4) (a63 a57 a56 z0 z48 z29 : Bool),
      Bit4.not (Bit4.and e u) = Bit4.ofBool a63 →
      Bit4.not (Bit4.and e v) = Bit4.ofBool a57 →
      Bit4.not (Bit4.and e w) = Bit4.ofBool a56 →
      Bit4.lut4 0x483f (Bit4.lut4 0x8000 w (Bit4.ofBool z0) (Bit4.ofBool z48) (Bit4.ofBool z29)) e v (Bit4.ofBool a63) =
        Bit4.ofBool (a57 != (a63 && !(!a56 && z0 && z48 && z29))) := by
    native_decide
  exact hcheck e u v w a63 a57 a56 z0 z48 z29 h63 h57 h56

theorem lut4_0x8000_eq_one_all :
    ∀ (a b c d : Bit4), Bit4.lut4 0x8000 a b c d = .one → a = .one ∧ b = .one ∧ c = .one ∧ d = .one := by
  decide

private theorem lut3_0x40_eq_one_b :
    ∀ (a b c : Bit4), Bit4.lut3 0x40 a b c = .one → b = .one := by
  decide

private theorem lut3_0x10_2296_eq :
    ∀ (e u : Bit4) (a63 a62 vz : Bool),
      (vz = true → e = .one) →
      Bit4.not (Bit4.and e u) = Bit4.ofBool a63 →
      Bit4.lut3 0x10 u (Bit4.ofBool a62) (Bit4.ofBool vz) = Bit4.ofBool (a63 && !a62 && vz) := by
  decide

theorem divBridge_pre_core (st : CircuitState) (W : Array Bit4)
    (hCells : ∀ (j : Nat) (hj : j < divBridgeCells.size), CombCellEq st W divBridgeCells[j])
    (a8 a9 a29 a30 a51 a52 a56 a57 a58 : Bool)
    (h672 : W.getD 672 .x = Bit4.ofBool a8)
    (h669 : W.getD 669 .x = Bit4.ofBool a9)
    (h609 : W.getD 609 .x = Bit4.ofBool a29)
    (h606 : W.getD 606 .x = Bit4.ofBool a30)
    (h5092 : W.getD 5092 .x = Bit4.ofBool a51)
    (h5094 : W.getD 5094 .x = Bit4.ofBool a52)
    (h4962 : W.getD 4962 .x = Bit4.ofBool a56)
    (h4964 : W.getD 4964 .x = Bit4.ofBool a57)
    (h4965 : W.getD 4965 .x = Bit4.ofBool a58) :
    W.getD 6751 .x = Bit4.ofBool (!a9 && !a8) ∧
    W.getD 6765 .x = Bit4.ofBool (!a30 && !a29) ∧
    W.getD 6788 .x = Bit4.ofBool (!a51 && !a52) ∧
    W.getD 6876 .x = Bit4.ofBool (!a58 && !a56 && !a57) := by
  have c1 : W.getD 2836 .x = Bit4.lut3 0xb0 (W.getD 1560 .x) (W.getD 1730 .x) (W.getD 2837 .x) := hCells 1 (by decide)
  have c2 : W.getD 2838 .x = Bit4.lut3 0xb0 (W.getD 1560 .x) (W.getD 1732 .x) (W.getD 2839 .x) := hCells 2 (by decide)
  have c3 : W.getD 2840 .x = Bit4.lut3 0xb0 (W.getD 1560 .x) (W.getD 1734 .x) (W.getD 2841 .x) := hCells 3 (by decide)
  have c4 : W.getD 2848 .x = Bit4.lut3 0xb0 (W.getD 1560 .x) (W.getD 1740 .x) (W.getD 2849 .x) := hCells 4 (by decide)
  have c5 : W.getD 2850 .x = Bit4.lut3 0xb0 (W.getD 1560 .x) (W.getD 1742 .x) (W.getD 2851 .x) := hCells 5 (by decide)
  have c7 : W.getD 1562 .x = Bit4.lut2 0x8 (W.getD 2824 .x) (W.getD 2825 .x) := hCells 7 (by decide)
  have c8 : W.getD 672 .x = Bit4.lut3 0x7f (W.getD 1204 .x) (W.getD 1205 .x) (W.getD 1206 .x) := hCells 8 (by decide)
  have c9 : W.getD 6788 .x = Bit4.lut4 0x8000 (W.getD 2824 .x) (W.getD 2825 .x) (W.getD 2850 .x) (W.getD 2848 .x) := hCells 9 (by decide)
  have c10 : W.getD 609 .x = Bit4.lut3 0x7f (W.getD 1635 .x) (W.getD 1636 .x) (W.getD 1637 .x) := hCells 10 (by decide)
  have c11 : W.getD 6751 .x = Bit4.lut4 0x4000 (W.getD 669 .x) (W.getD 1204 .x) (W.getD 1205 .x) (W.getD 1206 .x) := hCells 11 (by decide)
  have c13 : W.getD 4964 .x = Bit4.lut4 0x75ff (W.getD 1558 .x) (W.getD 1560 .x) (W.getD 1732 .x) (W.getD 2839 .x) := hCells 13 (by decide)
  have c14 : W.getD 4965 .x = Bit4.lut4 0x75ff (W.getD 1558 .x) (W.getD 1560 .x) (W.getD 1730 .x) (W.getD 2837 .x) := hCells 14 (by decide)
  have c15 : W.getD 4962 .x = Bit4.lut4 0x75ff (W.getD 1558 .x) (W.getD 1560 .x) (W.getD 1734 .x) (W.getD 2841 .x) := hCells 15 (by decide)
  have c16 : W.getD 6876 .x = Bit4.lut4 0x8000 (W.getD 1558 .x) (W.getD 2836 .x) (W.getD 2840 .x) (W.getD 2838 .x) := hCells 16 (by decide)
  have c19 : W.getD 5092 .x = Bit4.lut4 0x75ff (W.getD 1562 .x) (W.getD 1560 .x) (W.getD 1742 .x) (W.getD 2851 .x) := hCells 19 (by decide)
  have c20 : W.getD 5094 .x = Bit4.lut4 0x75ff (W.getD 1562 .x) (W.getD 1560 .x) (W.getD 1740 .x) (W.getD 2849 .x) := hCells 20 (by decide)
  have c21 : W.getD 6765 .x = Bit4.lut4 0x4000 (W.getD 606 .x) (W.getD 1635 .x) (W.getD 1636 .x) (W.getD 1637 .x) := hCells 21 (by decide)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [c11, h669]; exact lut4_0x4000_of_lut3_0x7f _ _ _ a9 a8 (c8.symm.trans h672)
  · rw [c21, h606]; exact lut4_0x4000_of_lut3_0x7f _ _ _ a30 a29 (c10.symm.trans h609)
  · rw [c9]
    have h1 : Bit4.not (Bit4.and (Bit4.lut2 0x8 (W.getD 2824 .x) (W.getD 2825 .x)) (W.getD 2850 .x)) = Bit4.ofBool a51 := by
      rw [← c7, c5, ← lut4_0x75ff_eq_nand_0xb0, ← c19, h5092]
    have h2 : Bit4.not (Bit4.and (Bit4.lut2 0x8 (W.getD 2824 .x) (W.getD 2825 .x)) (W.getD 2848 .x)) = Bit4.ofBool a52 := by
      rw [← c7, c4, ← lut4_0x75ff_eq_nand_0xb0, ← c20, h5094]
    exact lut4_0x8000_6788_eq _ _ _ _ a51 a52 h1 h2
  · rw [c16]
    have h1 : Bit4.not (Bit4.and (W.getD 1558 .x) (W.getD 2836 .x)) = Bit4.ofBool a58 := by
      rw [c1, ← lut4_0x75ff_eq_nand_0xb0, ← c14, h4965]
    have h2 : Bit4.not (Bit4.and (W.getD 1558 .x) (W.getD 2840 .x)) = Bit4.ofBool a56 := by
      rw [c3, ← lut4_0x75ff_eq_nand_0xb0, ← c15, h4962]
    have h3 : Bit4.not (Bit4.and (W.getD 1558 .x) (W.getD 2838 .x)) = Bit4.ofBool a57 := by
      rw [c2, ← lut4_0x75ff_eq_nand_0xb0, ← c13, h4964]
    exact lut4_0x8000_6876_eq _ _ _ _ a58 a56 a57 h1 h2 h3

theorem divBridge_post_core (st : CircuitState) (W : Array Bit4)
    (hCells : ∀ (j : Nat) (hj : j < divBridgeCells.size), CombCellEq st W divBridgeCells[j])
    (a47 a48 a56 a57 a62 a63 z0_28 z29_42 z43_47 z29_47 z48_55 z0_61 : Bool)
    (h47_imp : z43_47 = true → a47 = false)
    (h5091 : W.getD 5091 .x = Bit4.ofBool a47)
    (h5072 : W.getD 5072 .x = Bit4.ofBool a48)
    (h4962 : W.getD 4962 .x = Bit4.ofBool a56)
    (h4964 : W.getD 4964 .x = Bit4.ofBool a57)
    (h5009 : W.getD 5009 .x = Bit4.ofBool a62)
    (h2159 : W.getD 2159 .x = Bit4.ofBool a63)
    (h3741 : W.getD 3741 .x = Bit4.ofBool z0_28)
    (h6776 : W.getD 6776 .x = Bit4.ofBool z29_42)
    (h6871 : W.getD 6871 .x = Bit4.ofBool z43_47)
    (h6870 : W.getD 6870 .x = Bit4.ofBool z29_47)
    (h6790 : W.getD 6790 .x = Bit4.ofBool z48_55)
    (h6796 : W.getD 6796 .x = Bit4.ofBool z0_61) :
    W.getD 6781 .x = Bit4.ofBool (!a48 && z43_47 && z0_28 && z29_42) ∧
    W.getD 2314 .x = Bit4.ofBool (a57 != (a63 && !(!a56 && z0_28 && z48_55 && z29_47))) ∧
    W.getD 2296 .x = Bit4.ofBool (a63 && !a62 && z0_61) := by
  have c0 : W.getD 2826 .x = Bit4.lut3 0xb0 (W.getD 1560 .x) (W.getD 1719 .x) (W.getD 2827 .x) := hCells 0 (by decide)
  have c2 : W.getD 2838 .x = Bit4.lut3 0xb0 (W.getD 1560 .x) (W.getD 1732 .x) (W.getD 2839 .x) := hCells 2 (by decide)
  have c3 : W.getD 2840 .x = Bit4.lut3 0xb0 (W.getD 1560 .x) (W.getD 1734 .x) (W.getD 2841 .x) := hCells 3 (by decide)
  have c6 : W.getD 2856 .x = Bit4.lut3 0xb0 (W.getD 1560 .x) (W.getD 1746 .x) (W.getD 2857 .x) := hCells 6 (by decide)
  have c12 : W.getD 2159 .x = Bit4.lut4 0x75ff (W.getD 1558 .x) (W.getD 1560 .x) (W.getD 1719 .x) (W.getD 2827 .x) := hCells 12 (by decide)
  have c13 : W.getD 4964 .x = Bit4.lut4 0x75ff (W.getD 1558 .x) (W.getD 1560 .x) (W.getD 1732 .x) (W.getD 2839 .x) := hCells 13 (by decide)
  have c15 : W.getD 4962 .x = Bit4.lut4 0x75ff (W.getD 1558 .x) (W.getD 1560 .x) (W.getD 1734 .x) (W.getD 2841 .x) := hCells 15 (by decide)
  have c16 : W.getD 6876 .x = Bit4.lut4 0x8000 (W.getD 1558 .x) (W.getD 2836 .x) (W.getD 2840 .x) (W.getD 2838 .x) := hCells 16 (by decide)
  have c17 : W.getD 5091 .x = Bit4.lut4 0x75ff (W.getD 1562 .x) (W.getD 1560 .x) (W.getD 1748 .x) (W.getD 2859 .x) := hCells 17 (by decide)
  have c18 : W.getD 5072 .x = Bit4.lut4 0x75ff (W.getD 1562 .x) (W.getD 1560 .x) (W.getD 1746 .x) (W.getD 2857 .x) := hCells 18 (by decide)
  have c22 : W.getD 6794 .x = Bit4.lut3 0x40 (W.getD 4961 .x) (W.getD 6876 .x) (W.getD 6790 .x) := hCells 22 (by decide)
  have c23 : W.getD 6781 .x = Bit4.lut4 0x8000 (W.getD 2856 .x) (W.getD 6871 .x) (W.getD 3741 .x) (W.getD 6776 .x) := hCells 23 (by decide)
  have c24 : W.getD 6791 .x = Bit4.lut4 0x8000 (W.getD 2840 .x) (W.getD 3741 .x) (W.getD 6790 .x) (W.getD 6870 .x) := hCells 24 (by decide)
  have c25 : W.getD 6796 .x = Bit4.lut4 0x8000 (W.getD 6878 .x) (W.getD 3741 .x) (W.getD 6776 .x) (W.getD 6794 .x) := hCells 25 (by decide)
  have c26 : W.getD 2314 .x = Bit4.lut4 0x483f (W.getD 6791 .x) (W.getD 1558 .x) (W.getD 2838 .x) (W.getD 2159 .x) := hCells 26 (by decide)
  have c27 : W.getD 2296 .x = Bit4.lut3 0x10 (W.getD 2826 .x) (W.getD 5009 .x) (W.getD 6796 .x) := hCells 27 (by decide)
  have h63 : Bit4.not (Bit4.and (W.getD 1558 .x) (W.getD 2826 .x)) = Bit4.ofBool a63 := by
    rw [c0, ← lut4_0x75ff_eq_nand_0xb0, ← c12, h2159]
  refine ⟨?_, ?_, ?_⟩
  · rw [c23, h6871, h3741, h6776]
    have h1 : Bit4.not (Bit4.and (W.getD 1562 .x) (Bit4.lut3 0xb0 (W.getD 1560 .x) (W.getD 1748 .x) (W.getD 2859 .x))) = Bit4.ofBool a47 := by
      rw [← lut4_0x75ff_eq_nand_0xb0, ← c17, h5091]
    have h2 : Bit4.not (Bit4.and (W.getD 1562 .x) (W.getD 2856 .x)) = Bit4.ofBool a48 := by
      rw [c6, ← lut4_0x75ff_eq_nand_0xb0, ← c18, h5072]
    exact lut4_0x8000_6781_eq _ _ _ a47 a48 z43_47 z0_28 z29_42 h47_imp h1 h2
  · rw [c26, c24, h3741, h6790, h6870, h2159]
    have h57 : Bit4.not (Bit4.and (W.getD 1558 .x) (W.getD 2838 .x)) = Bit4.ofBool a57 := by
      rw [c2, ← lut4_0x75ff_eq_nand_0xb0, ← c13, h4964]
    have h56 : Bit4.not (Bit4.and (W.getD 1558 .x) (W.getD 2840 .x)) = Bit4.ofBool a56 := by
      rw [c3, ← lut4_0x75ff_eq_nand_0xb0, ← c15, h4962]
    exact lut4_0x483f_2314_eq _ _ _ _ a63 a57 a56 z0_28 z48_55 z29_47 h63 h57 h56
  · rw [c27, h5009, h6796]
    have himp : z0_61 = true → W.getD 1558 .x = .one := by
      intro hz
      have h96 : W.getD 6796 .x = .one := by rw [h6796, hz]; rfl
      have h94 : W.getD 6794 .x = .one := (lut4_0x8000_eq_one_all _ _ _ _ (c25.symm.trans h96)).2.2.2
      have h76 : W.getD 6876 .x = .one := lut3_0x40_eq_one_b _ _ _ (c22.symm.trans h94)
      exact (lut4_0x8000_eq_one_all _ _ _ _ (c16.symm.trans h76)).1
    exact lut3_0x10_2296_eq _ _ a63 a62 z0_61 himp h63

private theorem divS0_core (st : CircuitState) (W : Array Bit4)
    (hCells : ∀ (j : Nat) (hj : j < divS0Cells.size), CombCellEq st W divS0Cells[j])
    (s0 : BitVec 17) (sgn : Bool)
    (h7 : W.getD 7 .x = Bit4.ofBool true)
    (h6220 : W.getD 6220 .x = Bit4.ofBool true)
    (h2159 : W.getD 2159 .x = Bit4.ofBool sgn)
    (hs0 : wireBitsEq W (dpArg0Wires.extract 0 17) s0)
    (h6751 : W.getD 6751 .x = Bit4.ofBool (!(s0.getLsbD 9) && !(s0.getLsbD 8))) :
    wireBitsEq W (dpDivDividendDWires.extract 0 17) (if sgn then -s0 else s0) ∧
    W.getD 6757 .x = Bit4.ofBool (s0 == 0#17) := by
  unpack_wire_bits
  unroll_cone_3state hCells
  reduce_bit_goals
  clear_netlist_hyps
  bv_decide

private theorem divS1_core (st : CircuitState) (W : Array Bit4)
    (hCells : ∀ (j : Nat) (hj : j < divS1Cells.size), CombCellEq st W divS1Cells[j])
    (s1 : BitVec 12) (z17 sgn : Bool)
    (h7 : W.getD 7 .x = Bit4.ofBool true)
    (h6220 : W.getD 6220 .x = Bit4.ofBool true)
    (h6431 : W.getD 6431 .x = Bit4.ofBool true)
    (h2159 : W.getD 2159 .x = Bit4.ofBool sgn)
    (h6757 : W.getD 6757 .x = Bit4.ofBool z17)
    (hs1 : wireBitsEq W (dpArg0Wires.extract 17 29) s1) :
    wireBitsEq W (dpDivDividendDWires.extract 17 29)
      (if sgn then (if z17 then -s1 else ~~~s1) else s1) ∧
    W.getD 3741 .x = Bit4.ofBool (z17 && (s1 == 0#12)) := by
  unpack_wire_bits
  unroll_cone_3state hCells
  reduce_bit_goals
  clear_netlist_hyps
  bv_decide

private theorem divS2_core (st : CircuitState) (W : Array Bit4)
    (hCells : ∀ (j : Nat) (hj : j < divS2Cells.size), CombCellEq st W divS2Cells[j])
    (s2 : BitVec 19) (z29 sgn : Bool)
    (h7 : W.getD 7 .x = Bit4.ofBool true)
    (h6220 : W.getD 6220 .x = Bit4.ofBool true)
    (h6431 : W.getD 6431 .x = Bit4.ofBool true)
    (h2159 : W.getD 2159 .x = Bit4.ofBool sgn)
    (h3741 : W.getD 3741 .x = Bit4.ofBool z29)
    (hs2 : wireBitsEq W (dpArg0Wires.extract 29 48) s2)
    (h6765 : W.getD 6765 .x = Bit4.ofBool (!(s2.getLsbD 1) && !(s2.getLsbD 0))) :
    wireBitsEq W (dpDivDividendDWires.extract 29 48)
      (if sgn then (if z29 then -s2 else ~~~s2) else s2) ∧
    W.getD 6871 .x = Bit4.ofBool (s2.extractLsb' 14 5 == 0#5) ∧
    W.getD 6776 .x = Bit4.ofBool (s2.extractLsb' 0 14 == 0#14) ∧
    W.getD 6870 .x = Bit4.ofBool (s2 == 0#19) ∧
    W.getD 6784 .x = Bit4.ofBool (z29 && (s2 == 0#19)) := by
  unpack_wire_bits
  unroll_cone_3state hCells
  reduce_bit_goals
  clear_netlist_hyps
  bv_decide

theorem divS3a_core (st : CircuitState) (W : Array Bit4)
    (hCells : ∀ (j : Nat) (hj : j < divS3aCells.size), CombCellEq st W divS3aCells[j])
    (s3 : BitVec 16) (z29 z29_42 z43_47 : Bool)
    (h3741 : W.getD 3741 .x = Bit4.ofBool z29)
    (h6776 : W.getD 6776 .x = Bit4.ofBool z29_42)
    (h6871 : W.getD 6871 .x = Bit4.ofBool z43_47)
    (hs3 : wireBitsEq W (dpArg0Wires.extract 48 64) s3)
    (h6788 : W.getD 6788 .x = Bit4.ofBool (!(s3.getLsbD 3) && !(s3.getLsbD 4)))
    (h6876 : W.getD 6876 .x = Bit4.ofBool (!(s3.getLsbD 10) && !(s3.getLsbD 8) && !(s3.getLsbD 9))) :
    W.getD 6790 .x = Bit4.ofBool (s3.extractLsb' 0 8 == 0#8) ∧
    W.getD 6794 .x = Bit4.ofBool (s3.extractLsb' 0 12 == 0#12) ∧
    W.getD 6796 .x = Bit4.ofBool (z29 && z29_42 && z43_47 && (s3.extractLsb' 0 14 == 0#14)) := by
  unpack_wire_bits
  unroll_cone_3state hCells
  reduce_bit_goals
  clear_netlist_hyps
  bv_decide

private theorem divS3b_core (st : CircuitState) (W : Array Bit4)
    (hCells : ∀ (j : Nat) (hj : j < divS3bCells.size), CombCellEq st W divS3bCells[j])
    (s3 : BitVec 16) (z29 z29_42 z43_47 : Bool)
    (h7 : W.getD 7 .x = Bit4.ofBool true)
    (h6220 : W.getD 6220 .x = Bit4.ofBool true)
    (h6431 : W.getD 6431 .x = Bit4.ofBool true)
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
    wireBitsEq W (dpDivDividendDWires.extract 48 64)
      (if s3.getLsbD 15 then (if (z29 && z29_42 && z43_47) then -s3 else ~~~s3) else s3) ∧
    W.getD 7336 .x = Bit4.ofBool (s3.getLsbD 15) := by
  unpack_wire_bits
  unroll_cone_3state hCells
  reduce_bit_goals
  clear_netlist_hyps
  bv_decide

theorem abs64_slice_spec (arg0 : BitVec 64) :
    let absA := if arg0.getLsbD 63 then -arg0 else arg0
    let s0 := arg0.extractLsb' 0 17
    let s1 := arg0.extractLsb' 17 12
    let s2 := arg0.extractLsb' 29 19
    let s3 := arg0.extractLsb' 48 16
    let z17 := (s0 == 0#17)
    let z29 := (z17 && (s1 == 0#12))
    let z29_42 := (s2.extractLsb' 0 14 == 0#14)
    let z43_47 := (s2.extractLsb' 14 5 == 0#5)
    absA.extractLsb' 0 17 = (if arg0.getLsbD 63 then -s0 else s0) ∧
    absA.extractLsb' 17 12 = (if arg0.getLsbD 63 then (if z17 then -s1 else ~~~s1) else s1) ∧
    absA.extractLsb' 29 19 = (if arg0.getLsbD 63 then (if z29 then -s2 else ~~~s2) else s2) ∧
    absA.extractLsb' 48 16 = (if arg0.getLsbD 63 then (if (z29 && z29_42 && z43_47) then -s3 else ~~~s3) else s3) ∧
    (s2 == 0#19) = (z29_42 && z43_47) ∧
    (z43_47 = true → arg0.getLsbD 47 = false) := by
  bv_decide

private theorem divDividLoad_equiv (st : CircuitState) (rst rx : Bool) (arg0 : BitVec 64)
    (h7 : (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs rst rx))).getD 7 .x = Bit4.ofBool true)
    (h6220 : (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs rst rx))).getD 6220 .x = Bit4.ofBool true)
    (h6431 : (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs rst rx))).getD 6431 .x = Bit4.ofBool true)
    (ha0 : wireBitsEq (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs rst rx))) dpArg0Wires arg0) :
    let W := evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs rst rx))
    wireBitsEq W dpDivDividendDWires (if arg0.getLsbD 63 then -arg0 else arg0) ∧
    W.getD 7336 .x = Bit4.ofBool (arg0.getLsbD 63) := by
  intro W
  have hBr := checkConeCells_sound serviceNetlist divBridgeIndices divBridgeCells
    serviceNetlist_ssa divBridgeValid st (seedAll serviceNetlist st (svcInputs rst rx)) (seedAll_size _ _ _)
  have hC0 := checkConeCells_sound serviceNetlist divS0Indices divS0Cells
    serviceNetlist_ssa divS0Valid st (seedAll serviceNetlist st (svcInputs rst rx)) (seedAll_size _ _ _)
  have hC1 := checkConeCells_sound serviceNetlist divS1Indices divS1Cells
    serviceNetlist_ssa divS1Valid st (seedAll serviceNetlist st (svcInputs rst rx)) (seedAll_size _ _ _)
  have hC2 := checkConeCells_sound serviceNetlist divS2Indices divS2Cells
    serviceNetlist_ssa divS2Valid st (seedAll serviceNetlist st (svcInputs rst rx)) (seedAll_size _ _ _)
  have hC3a := checkConeCells_sound serviceNetlist divS3aIndices divS3aCells
    serviceNetlist_ssa divS3aValid st (seedAll serviceNetlist st (svcInputs rst rx)) (seedAll_size _ _ _)
  have hC3b := checkConeCells_sound serviceNetlist divS3bIndices divS3bCells
    serviceNetlist_ssa divS3bValid st (seedAll serviceNetlist st (svcInputs rst rx)) (seedAll_size _ _ _)
  have hBit : ∀ i (hi : i < 64), W.getD (dpArg0Wires.getD i 0) .x = Bit4.ofBool (arg0.getLsbD i) := ha0
  have h672 : W.getD 672 .x = Bit4.ofBool (arg0.getLsbD 8) := by
    have : dpArg0Wires.getD 8 0 = 672 := by decide
    rw [← this]; exact hBit 8 (by omega)
  have h669 : W.getD 669 .x = Bit4.ofBool (arg0.getLsbD 9) := by
    have : dpArg0Wires.getD 9 0 = 669 := by decide
    rw [← this]; exact hBit 9 (by omega)
  have h609 : W.getD 609 .x = Bit4.ofBool (arg0.getLsbD 29) := by
    have : dpArg0Wires.getD 29 0 = 609 := by decide
    rw [← this]; exact hBit 29 (by omega)
  have h606 : W.getD 606 .x = Bit4.ofBool (arg0.getLsbD 30) := by
    have : dpArg0Wires.getD 30 0 = 606 := by decide
    rw [← this]; exact hBit 30 (by omega)
  have h5091 : W.getD 5091 .x = Bit4.ofBool (arg0.getLsbD 47) := by
    have : dpArg0Wires.getD 47 0 = 5091 := by decide
    rw [← this]; exact hBit 47 (by omega)
  have h5072 : W.getD 5072 .x = Bit4.ofBool (arg0.getLsbD 48) := by
    have : dpArg0Wires.getD 48 0 = 5072 := by decide
    rw [← this]; exact hBit 48 (by omega)
  have h5092 : W.getD 5092 .x = Bit4.ofBool (arg0.getLsbD 51) := by
    have : dpArg0Wires.getD 51 0 = 5092 := by decide
    rw [← this]; exact hBit 51 (by omega)
  have h5094 : W.getD 5094 .x = Bit4.ofBool (arg0.getLsbD 52) := by
    have : dpArg0Wires.getD 52 0 = 5094 := by decide
    rw [← this]; exact hBit 52 (by omega)
  have h4962 : W.getD 4962 .x = Bit4.ofBool (arg0.getLsbD 56) := by
    have : dpArg0Wires.getD 56 0 = 4962 := by decide
    rw [← this]; exact hBit 56 (by omega)
  have h4964 : W.getD 4964 .x = Bit4.ofBool (arg0.getLsbD 57) := by
    have : dpArg0Wires.getD 57 0 = 4964 := by decide
    rw [← this]; exact hBit 57 (by omega)
  have h4965 : W.getD 4965 .x = Bit4.ofBool (arg0.getLsbD 58) := by
    have : dpArg0Wires.getD 58 0 = 4965 := by decide
    rw [← this]; exact hBit 58 (by omega)
  have h5009 : W.getD 5009 .x = Bit4.ofBool (arg0.getLsbD 62) := by
    have : dpArg0Wires.getD 62 0 = 5009 := by decide
    rw [← this]; exact hBit 62 (by omega)
  have h2159 : W.getD 2159 .x = Bit4.ofBool (arg0.getLsbD 63) := by
    have : dpArg0Wires.getD 63 0 = 2159 := by decide
    rw [← this]; exact hBit 63 (by omega)
  have hPre := divBridge_pre_core st W hBr
    (arg0.getLsbD 8) (arg0.getLsbD 9) (arg0.getLsbD 29) (arg0.getLsbD 30)
    (arg0.getLsbD 51) (arg0.getLsbD 52) (arg0.getLsbD 56) (arg0.getLsbD 57) (arg0.getLsbD 58)
    h672 h669 h609 h606 h5092 h5094 h4962 h4964 h4965
  have hSl := abs64_slice_spec arg0
  dsimp only at hSl
  have ha0Slice : ∀ lo len (h : lo + len ≤ 64), wireBitsEq W (dpArg0Wires.extract lo (lo + len)) (arg0.extractLsb' lo len) := by
    intro lo len h k hk
    exact eq_of_ofDual_le (wireBitsDual_slice (wireBitsDual_of_eq ha0) lo len h k hk)
  have ha0_s0 := ha0Slice 0 17 (by omega)
  have ha0_s1 := ha0Slice 17 12 (by omega)
  have ha0_s2 := ha0Slice 29 19 (by omega)
  have ha0_s3 := ha0Slice 48 16 (by omega)
  have h0 := divS0_core st W hC0 (arg0.extractLsb' 0 17) (arg0.getLsbD 63) h7 h6220 h2159 ha0_s0
    (by simpa [BitVec.getLsbD_extractLsb'] using hPre.1)
  have h1 := divS1_core st W hC1 (arg0.extractLsb' 17 12) (arg0.extractLsb' 0 17 == 0#17) (arg0.getLsbD 63)
    h7 h6220 h6431 h2159 h0.2 ha0_s1
  have h2 := divS2_core st W hC2 (arg0.extractLsb' 29 19)
    ((arg0.extractLsb' 0 17 == 0#17) && (arg0.extractLsb' 17 12 == 0#12)) (arg0.getLsbD 63)
    h7 h6220 h6431 h2159 h1.2 ha0_s2
    (by simpa [BitVec.getLsbD_extractLsb'] using hPre.2.1)
  have h3a := divS3a_core st W hC3a (arg0.extractLsb' 48 16)
    ((arg0.extractLsb' 0 17 == 0#17) && (arg0.extractLsb' 17 12 == 0#12))
    ((arg0.extractLsb' 29 19).extractLsb' 0 14 == 0#14)
    ((arg0.extractLsb' 29 19).extractLsb' 14 5 == 0#5)
    h1.2 h2.2.2.1 h2.2.1 ha0_s3
    (by simpa [BitVec.getLsbD_extractLsb'] using hPre.2.2.1)
    (by simpa [BitVec.getLsbD_extractLsb'] using hPre.2.2.2)
  have h6870' : W.getD 6870 .x = Bit4.ofBool
      (((arg0.extractLsb' 29 19).extractLsb' 0 14 == 0#14) && ((arg0.extractLsb' 29 19).extractLsb' 14 5 == 0#5)) := by
    rw [h2.2.2.2.1, hSl.2.2.2.2.1]
  have h6784' : W.getD 6784 .x = Bit4.ofBool
      (((arg0.extractLsb' 0 17 == 0#17) && (arg0.extractLsb' 17 12 == 0#12)) &&
       ((arg0.extractLsb' 29 19).extractLsb' 0 14 == 0#14) &&
       ((arg0.extractLsb' 29 19).extractLsb' 14 5 == 0#5)) := by
    rw [h2.2.2.2.2, hSl.2.2.2.2.1]; simp only [Bool.and_assoc]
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
  have h3b := divS3b_core st W hC3b (arg0.extractLsb' 48 16)
    ((arg0.extractLsb' 0 17 == 0#17) && (arg0.extractLsb' 17 12 == 0#12))
    ((arg0.extractLsb' 29 19).extractLsb' 0 14 == 0#14)
    ((arg0.extractLsb' 29 19).extractLsb' 14 5 == 0#5)
    h7 h6220 h6431 h1.2 h2.2.2.1 h2.2.1 h6870' h6784' ha0_s3
    (by simpa [BitVec.getLsbD_extractLsb'] using hPre.2.2.1)
    (by simpa [BitVec.getLsbD_extractLsb'] using hPre.2.2.2)
    h3a.1 h3a.2.1 h3a.2.2
    (by simpa [BitVec.getLsbD_extractLsb'] using hPost.1)
    (by simpa [BitVec.getLsbD_extractLsb'] using hPost.2.1)
    (by simpa [BitVec.getLsbD_extractLsb'] using hPost.2.2)
  refine ⟨fun k hk => ?_, by simpa [BitVec.getLsbD_extractLsb'] using h3b.2⟩
  have hsz : dpDivDividendDWires.size = 64 := by decide
  have hExtGet : ∀ lo hi j, lo + j < hi → hi ≤ dpDivDividendDWires.size →
      (dpDivDividendDWires.extract lo hi).getD j 0 = dpDivDividendDWires.getD (lo + j) 0 := by
    intro lo hi j hj hhi
    simp [Array.getD, Array.size_extract, Array.getElem_extract, show j < min hi dpDivDividendDWires.size - lo by omega,
          show lo + j < dpDivDividendDWires.size by omega]
  by_cases h17 : k < 17
  · have hq := h0.1 k h17
    rw [hExtGet 0 17 k (by omega) (by omega), Nat.zero_add] at hq
    rw [hq, ← hSl.1]; simp [h17]
  · by_cases h29 : k < 29
    · have hq := h1.1 (k - 17) (by omega)
      rw [hExtGet 17 29 (k - 17) (by omega) (by omega), show 17 + (k - 17) = k by omega] at hq
      rw [hq, ← hSl.2.1]; simp [show k - 17 < 12 by omega, show 17 + (k - 17) = k by omega]
    · by_cases h48 : k < 48
      · have hq := h2.1 (k - 29) (by omega)
        rw [hExtGet 29 48 (k - 29) (by omega) (by omega), show 29 + (k - 29) = k by omega] at hq
        rw [hq, ← hSl.2.2.1]; simp [show k - 29 < 19 by omega, show 29 + (k - 29) = k by omega]
      · have hq := h3b.1 (k - 48) (by omega)
        have h63' : (arg0.extractLsb' 48 16).getLsbD 15 = arg0.getLsbD 63 := by simp
        rw [hExtGet 48 64 (k - 48) (by omega) (by omega), show 48 + (k - 48) = k by omega] at hq
        rw [hq, h63', ← hSl.2.2.2.1]; simp [show k - 48 < 16 by omega, show 48 + (k - 48) = k by omega]

private theorem dpArg1_bit_eq_of_pc {pc : BitVec 8} {ii : BitVec 9} {lat : CoreReadLatches} :
    ((pc == 8#8 || pc == 65#8 || pc == 96#8) = true →
      (dpArg1Spec pc ii lat).getLsbD 63 = lat.den.getLsbD 47 ∧
      (dpArg1Spec pc ii lat).getLsbD 31 = lat.den.getLsbD 31) ∧
    (pc = 52#8 →
      (dpArg1Spec pc ii lat).getLsbD 63 = lat.sum_.getLsbD 39 ∧
      (dpArg1Spec pc ii lat).getLsbD 31 = lat.sum_.getLsbD 31) ∧
    (pc = 82#8 →
      (dpArg1Spec pc ii lat).getLsbD 31 = lat.a.getLsbD 31 ∧
      (dpArg1Spec pc ii lat).extractLsb' 47 17 = lat.a.extractLsb' 47 17) := by
  have hS48 : ∀ v : BitVec 48, (v.signExtend 64).getLsbD 63 = v.getLsbD 47 ∧ (v.signExtend 64).getLsbD 31 = v.getLsbD 31 := by
    intro v; bv_decide
  have hS40 : ∀ v : BitVec 40, (v.signExtend 64).getLsbD 63 = v.getLsbD 39 ∧ (v.signExtend 64).getLsbD 31 = v.getLsbD 31 := by
    intro v; bv_decide
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · simp only [Bool.or_eq_true, beq_iff_eq] at h
    rcases h with (rfl | rfl) | rfl <;> exact hS48 lat.den
  · subst h; exact hS40 lat.sum_
  · subst h; exact ⟨rfl, rfl⟩

private theorem dpArg1_div_const (pc : BitVec 8) (hdiv : isDivPc pc = true)
    (hnc : !(pc == 8#8 || pc == 52#8 || pc == 65#8 || pc == 82#8 || pc == 96#8) = true)
    (ii : BitVec 9) (lat : CoreReadLatches) :
    (dpArg1Spec pc ii lat).getLsbD 31 = false ∧ (dpArg1Spec pc ii lat).extractLsb' 47 17 = 0#17 := by
  have hcases : pc = 12#8 ∨ pc = 16#8 ∨ pc = 20#8 ∨ pc = 26#8 ∨ pc = 27#8 ∨ pc = 34#8 ∨ pc = 35#8 ∨
                pc = 45#8 ∨ pc = 55#8 ∨ pc = 69#8 ∨ pc = 73#8 ∨ pc = 86#8 := by
    revert pc hdiv hnc; bv_decide
  have h256 : (256#64).getLsbD 31 = false ∧ (256#64).extractLsb' 47 17 = 0#17 := by decide
  have h512 : (512#64).getLsbD 31 = false ∧ (512#64).extractLsb' 47 17 = 0#17 := by decide
  have h16k : (16384#64).getLsbD 31 = false ∧ (16384#64).extractLsb' 47 17 = 0#17 := by decide
  have h8m : (8388608#64).getLsbD 31 = false ∧ (8388608#64).extractLsb' 47 17 = 0#17 := by decide
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h256
  · exact h256
  · exact h512
  · exact h16k
  · exact h16k
  · exact h16k
  · exact h16k
  · exact h8m
  · exact h512
  · exact h512
  · exact h512
  · exact h512

private theorem dpArg1_div_sext (pc : BitVec 8)
    (hs : (pc == 8#8 || pc == 52#8 || pc == 65#8 || pc == 96#8) = true)
    (ii : BitVec 9) (lat : CoreReadLatches) :
    (dpArg1Spec pc ii lat).extractLsb' 47 17 =
      if (dpArg1Spec pc ii lat).getLsbD 63 then 0x1FFFF#17 else 0#17 := by
  have hcases : pc = 8#8 ∨ pc = 52#8 ∨ pc = 65#8 ∨ pc = 96#8 := by
    revert pc hs; bv_decide
  have hExt48 : ∀ (v : BitVec 48),
      (v.signExtend 64).extractLsb' 47 17 = if (v.signExtend 64).getLsbD 63 then 0x1FFFF#17 else 0#17 := by
    intro v; bv_decide
  have hExt40 : ∀ (v : BitVec 40),
      (v.signExtend 64).extractLsb' 47 17 = if (v.signExtend 64).getLsbD 63 then 0x1FFFF#17 else 0#17 := by
    intro v; bv_decide
  rcases hcases with rfl | rfl | rfl | rfl
  · exact hExt48 lat.den
  · exact hExt40 lat.sum_
  · exact hExt48 lat.den
  · exact hExt48 lat.den

set_option maxRecDepth 2000 in
theorem core_div_load_equiv (st : CircuitState) (rst rx : Bool)
    (pc : BitVec 8) (hdiv : isDivPc pc = true) (ii : BitVec 9) (lat : CoreReadLatches)
    (hk1 : dpArg1KnownSpec pc lat = true)
    (h7 : (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs rst rx))).getD 7 .x = Bit4.ofBool true)
    (h6220 : (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs rst rx))).getD 6220 .x = Bit4.ofBool true)
    (h6431 : (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs rst rx))).getD 6431 .x = Bit4.ofBool true)
    (hpcW : wireBitsEq (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs rst rx))) ctrlPcWires pc)
    (ha0 : wireBitsEq (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs rst rx))) dpArg0Wires (dpArg0Spec pc lat))
    (ha1 : wireBitsEq (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs rst rx))) dpArg1Wires (dpArg1Spec pc ii lat))
    (hlat : CoreReadLatchesHw (evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs rst rx))) lat) :
    let W := evalCombAll serviceNetlist st (seedAll serviceNetlist st (svcInputs rst rx))
    let a0 := dpArg0Spec pc lat
    let a1 := dpArg1Spec pc ii lat
    wireBitsEq W dpDivDivisorDWires a1 ∧
    W.getD 6597 .x = Bit4.ofBool (a1 == 0#64) ∧
    wireBitsEq W dpDivDividendDWires (if a0.getLsbD 63 then -a0 else a0) ∧
    W.getD 7336 .x = Bit4.ofBool (a0.getLsbD 63) := by
  rcases hlat with ⟨_, _, _, hDen, hA, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hSum, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  have hC1 := checkConeCells_sound serviceNetlist divDivisLoadConeIndices divDivisLoadConeCells
    serviceNetlist_ssa divDivisLoadConeValid st (seedAll serviceNetlist st (svcInputs rst rx)) (seedAll_size _ _ _)
  have hb1 := @dpArg1_bit_eq_of_pc pc ii lat
  have h1 := divDivisLoad_core st _ hC1 pc hdiv (dpArg1Spec pc ii lat)
    (fun hnc => dpArg1_div_const pc hdiv hnc ii lat)
    (fun hs => dpArg1_div_sext pc hs ii lat)
    h7 h6220 hpcW ha1
    (by cases h : (pc == 8#8 || pc == 65#8 || pc == 96#8)
        · exact ofDual_x _ _
        · have hk : lat.denK = true := by
            simp only [Bool.or_eq_true, beq_iff_eq] at h
            rcases h with (rfl | rfl) | rfl <;> simpa [dpArg1KnownSpec, dpArg1Known] using hk1
          have hw : denRdWires.getD 47 0 = 4369 := by decide
          rw [(hb1.1 h).1, ← hw, ← hk]; exact hDen 47 (by omega))
    (by cases h : (pc == 8#8 || pc == 65#8 || pc == 96#8)
        · exact ofDual_x _ _
        · have hk : lat.denK = true := by
            simp only [Bool.or_eq_true, beq_iff_eq] at h
            rcases h with (rfl | rfl) | rfl <;> simpa [dpArg1KnownSpec, dpArg1Known] using hk1
          have hw : denRdWires.getD 31 0 = 2976 := by decide
          rw [(hb1.1 h).2, ← hw, ← hk]; exact hDen 31 (by omega))
    (by cases h : (pc == 52#8)
        · exact ofDual_x _ _
        · have heq := beq_iff_eq.mp h
          have hk : lat.sumK = true := by subst heq; simpa [dpArg1KnownSpec, dpArg1Known] using hk1
          have hw : sumRdWires.getD 39 0 = 3238 := by decide
          rw [(hb1.2.1 heq).1, ← hw, ← hk]; exact hSum 39 (by omega))
    (by cases h : (pc == 52#8)
        · exact ofDual_x _ _
        · have heq := beq_iff_eq.mp h
          have hk : lat.sumK = true := by subst heq; simpa [dpArg1KnownSpec, dpArg1Known] using hk1
          have hw : sumRdWires.getD 31 0 = 4815 := by decide
          rw [(hb1.2.1 heq).2, ← hw, ← hk]; exact hSum 31 (by omega))
    (by cases h : (pc == 82#8)
        · exact ofDual_x _ _
        · have heq := beq_iff_eq.mp h
          have hk : lat.aK = true := by subst heq; simpa [dpArg1KnownSpec, dpArg1Known] using hk1
          have hw : aRdWires.getD 31 0 = 2970 := by decide
          rw [(hb1.2.2 heq).1, ← hw, ← hk]; exact hA 31 (by omega))
    (by cases h : (pc == 82#8)
        · exact wireBitsDual_false _ _ _
        · have heq := beq_iff_eq.mp h
          have hk : lat.aK = true := by subst heq; simpa [dpArg1KnownSpec, dpArg1Known] using hk1
          rw [(hb1.2.2 heq).2, ← hk]; exact wireBitsDual_slice hA 47 17 (by omega))
  have h2 := divDividLoad_equiv st rst rx (dpArg0Spec pc lat) h7 h6220 h6431 ha0
  exact ⟨h1.1, h1.2, h2.1, h2.2⟩

end Stories260k.Proof.CoreDatapathDiv
