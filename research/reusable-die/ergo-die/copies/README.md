# Keeping the second copies through synthesis

The die computes many safety decisions twice, or stores a state as a code of several bits. One upset bit then causes a contradiction, which is intended to stop the die. Synthesis tools look for equal registers and gates and merge them. They can turn two copies into one without an error message.

This folder has the list of these copies, the settings that keep them in Yosys, and a script that counts them in the final cells.

We mapped the 79 parts of the die that contain such copies, each on its own. With the settings, all 79 pass the [listed checks](#the-count). Without them, only 40 do. This doesn't show that the list is complete, that the two copies share no gates, or that the finished chip resists a fault. [Limits](#limits) has the details.

## The list

[`list.tsv`](list.tsv) has one line for each register, array, net and module in the die that is a second copy, the first copy of one, or a code. [`copies.py`](copies.py) builds it from the source at the full size of the die (64 layers):

- everything that the source marks with `keep`, `dont_touch` or `keep_hierarchy`
- the partner of each marked item
- pairs that the source doesn't mark at all, found by their names
- more that we found by reading the source, such as the 11 copies `rp_c` of the row pointer in `ergo_kv_open`, each compared with `rel_ptr` in every clock
- checks that the source makes a second time inside another signal's expression, without a name of their own. For example, `row_valid` in `ergo_kv_open` decodes the state of a row again that `row_open` has already checked
- pairs that the source writes directly at the ports of an instance, such as `die.go` and `die.go_n` in `ergo_die_dp`. The list calls them `port`
- the valid bits, tags and phase counters of the two AES pipes `aes_a` and `aes_b` in `ergo_kv_ks`. The pipes work on different data, but these bits must agree

`copies.py list` stops at any other name that sounds like a second copy, until someone has decided what it is.

The last two columns come from the mapped cells:

- **Gates shared with the first copy.** `8 of 17` means that 17 gates stand behind the second copy, back to the registers, and 8 of them also stand behind the first. Inverters and buffers don't count. The source itself makes many copies share gates, for example when one signal tells both registers to load. An upset in such a gate reaches both copies.
- **Without the settings.** What this map does with the item if the settings don't protect it:
  - `merges`: it no longer has a flip-flop or a last gate of its own
  - `shares 478 of 479`: a second net that now shares more of its gates with the first copy than with the setting
  - `its gates merge`: a register that stays, but shares more gates with the first copy
  - `stays apart`: this map keeps the copy anyway. For a net, the count still notices that its own module is missing. For a register, it notices nothing. The setting still belongs to the list, because another tool or version can decide differently. It can also mean that the module of the first copy still protects the pair. For `bad_tag` and `tag_stage2` in `ergo_kv_open`, either setting alone is enough. Without both, the two comparators become one
  - `dissolved`: a module that is no longer there

For a second net, only its own setting was left out. In `ergo_kv_path`, where one map takes long, those of all second nets were left out together. For registers and arrays, no setting was used at all.

## The settings

| What to keep | Setting for Yosys 0.68 |
|---|---|
| Registers and codes | After `proc`, run [`keep_registers.ys`](keep_registers.ys). It turns off recoding of state machines and marks every flip-flop cell, listed or not. Marked arrays are also turned into flip-flops. |
| Modules that exist twice | Keep the `keep_hierarchy` marks of the source. Don't dissolve them before the mapping has finished. |
| Nets computed twice | Put the gates of each second net into a module of its own with `submod`, and mark it `keep_hierarchy`. Do the same for second copies at a port and for marked nets without a second copy. A `keep` mark on the net keeps only its name. Both nets can still come from one gate. |
| Coarse steps | Run [`coarse_safe.ys`](coarse_safe.ys). It leaves out `peepopt` and `alumacc`. |

`copies.py map` applies all four. Registers need no list, since all of them are kept. Nets do need it.

[`shiftx.v`](shiftx.v) only saves gates and time. It maps reads from wide tables with fewer gates. [`shiftx.ys`](shiftx.ys) proves it equal to Yosys's own rule on a 64-bit table.

**Other tools.** We ran only Yosys. Every other tool needs the same four things, and the count at the end.

- **AMD Vivado**, from its [synthesis guide](https://docs.amd.com/r/2022.1-English/ug901-vivado-synthesis/Using-Synthesis-Settings): `DONT_TOUCH` on registers, nets and modules, `FSM_ENCODING` set to `none`, and the option `-keep_equivalent_registers`. Not run.
- **Synopsys and Cadence tools:** we haven't read their manuals or run them. Look up how to forbid merging of equal and of opposite registers, recoding of state machines, and optimization across marked modules.

## The count

```sh
export LIB=/path/to/asap7           # five liberty files of the ASAP7 RVT cells, typical corner; copies.py names them
python3 copies.py list work             # about 10 minutes; stops if the source no longer matches list.tsv
python3 copies.py map work settings     # about two hours
python3 copies.py count work settings
python3 copies.py controls work
python3 copies.py equal work            # about an hour and a half; equal and opposite registers in every module with controls, listed or not
```

To fill the last two columns of the list again, also run `map work none`, `map work without` and then `measure work`.

It needs Yosys 0.68, sv2v 0.0.13 and Python 3.10. `count` reads the final cells after the last clean-up and requires:

- a flip-flop of its own for every register bit, the same one as before the mapping
- a last gate of its own for every net, also against every other listed net
- behind the two copies of each pair, back to the registers: no more shared gates than the list says. Another version of Yosys may share a few more without harm. Then someone has to read the new gates before the list is changed
- every listed module, and every module that the settings made for one net, with gates in it
- for every net that should have a module of its own: its last gate is in such a module

It ends with an error if one is missing, merged or present under only one name, or if Yosys or ABC gives no area or longest path.

**Exceptions.** The first two points don't hold for every bit. The numbers are for the maps with the settings:

- 292 bits are constant in the final cells, such as the bits that are 0 in every value of a code. The count skips them and doesn't check that they were constant before the mapping.
- 256 register bits are in the output register of a memory block. Each needs an output of its own, but it isn't compared with the flip-flop from before the mapping. The count only checks that some read port of the block has a clock.
- A net bit may share its last gate with another bit of the same net (57 bits), or with a net on the same side (539 bits; both are first copies, or both are second copies). The other copy still has gates of its own. One more bit shares it with another name of the same signal in the source.

**What the number of shared gates can't show.** The count notices a merge only if the number rises. Sometimes it doesn't. In `ergo_kv_open`, `row_valid` repeats the check of `row_open`, but it also uses the row that `row_open` has let through. So all gates of `row_open` stand behind `row_valid` anyway, even when the repeated check is kept. If a tool merges the two checks, the number stays the same or even falls. For this pair, the count therefore stops at the last gate of `row_open` and sees the merge. Another pair of this kind may still be unknown. The count also leaves out inverters, so it doesn't notice when two copies share one. Without its setting, `die.go_n` shares one with `die.go`. "No more shared gates than the list says" therefore doesn't prove that two copies are independent.

What stands in for it is the setting itself. The gates of a second net are in a module of their own, and while that module is kept, no other logic can use them. The count checks for each of these nets that its last gate is in such a module. So it notices when the setting for one net is left out, even if no number changes. Nets without gates of their own, such as the output of an instance, need no such module. Three signals have two names in the list, for example `fault_b` and `fault_b_cone`. There one of the two settings is enough. For registers, it checks that each bit has a flip-flop of its own, but not that the setting was applied.

**Result: with the settings, all 79 units pass these checks.** One of each unit holds 14,363 register bits, 5,374 net bits and 45 modules from the list. No copy turned out to be impossible to keep.

| | With the settings | Without |
|---|---|---|
| Units that pass | [79 of 79](results/count_settings.txt) | [40 of 79](results/count_none.txt) |
| Area of the units, each as often as the die has it | 15.42 mm² | 14.62 mm² |
| Longest path in any unit (`kv_record_kdf`) | 4,028 ps | 4,002 ps |

15.42 mm² is the sum of these units, not the area of the die. The source doesn't say that the longest path may take several clocks. Nothing here sets a clock speed for the die.

The settings cost 5.5% more area. About half of that is in the two AES pipes of `ergo_kv_ks`. Their data blocks differ only in a counter, so without the settings the tool merges many of their data registers, which aren't second copies. In the units that are slowest without them (above 900 ps), the longest path grows by about 10% at most, in `ergo_kv_open` from 1,002 to 1,104 ps. In faster units it can grow more. The largest change is in one `gather_lane`, from 530 to 802 ps. These figures are for mapped cells without wires.

**Controls.** Each change below must be noticed, and nothing else may be reported. There is one exception. When a net is left out, the tool optimizes its gates together with the rest of the unit. The numbers of other pairs in the unit may then change too, and may also rise.

| What was changed | What the count reported |
|---|---|
| The code `valid_token` left out of the settings | Bits 2, 5 and 7 merged with bit 0 |
| The register `wiping_b` left out | Merged with `wiping_a` |
| The net `take_b` left out | No module of its own, same last gate as `take_a`, and more shared gates |
| The net `conf_match2` left out | No module of its own, and more gates shared with `conf_match1` |
| The net `cc_ne_b` left out | No module of its own, and more gates shared with `rr_cceq` |
| The net `tag_match` left out | No module of its own, and more gates shared with `failed_q` |
| The net `row_open` left out | No module of its own, and more gates shared with `row_valid` |
| The net `root_okb` left out | No module of its own. Its own number stays 0 |
| The port `die.go_n` left out | No module of its own. Its own number stays 0 |
| `wiping_b` merged by hand, before and after the mapping | Merged with `wiping_a` |
| The name `wiping_b` removed, before and after the mapping | 0 of 1 bits found |
| A gate that the library doesn't have | No area of the gates, no longest path |
| No flip-flop area in Yosys's report | No area of the flip-flops |

All thirteen were [noticed](results/controls.txt). The two changes of `wiping_b` by hand are made in the cells before and after the mapping alike. So they don't show what the count does when only the final cells change.

## The checker

[`check_copies.py`](check_copies.py) reads the two snapshots that `save_registers.ys` and `save_mapped.ys` write. `copies.py` uses it, and it also works alone on a list of pairs. It accepts only:

- one flat module for each snapshot, in Yosys's JSON format
- flip-flops of one bit: Yosys's own cells before the mapping, ASAP7 cells after it
- pins with a direction in the file, or ASAP7 pin names
- one driver for each signal

It stops at anything else. It doesn't check that the cells still do what the source says, and it doesn't see placement, wires or timing.

## Limits

- **The whole die wasn't mapped at once.** It's mapped as 79 separate units, which are all the modules with an item from the list. Whoever maps the whole die has to keep the registers marked there too, and count again.
- **The list may miss a copy.** Pairs without any mark were found by name or by reading. Three searches look for more:
  - `copies.py list` stops at names that sound like a second copy and that nobody has explained.
  - `copies.py equal` looks for registers that always hold equal or opposite values, whatever their names. We read every group in its [result](results/equal.txt) and found no protective pair that the list lacks. But random values don't reach every state. In `ergo_kv_open`, `ergo_kv_path`, `ergo_kv_digest` and `ergo_token_seq`, large groups remain that say nothing. There the list rests on reading. In `ergo_mlkem1024_seq`, the search stopped at its limit of steps. The search skips 18 arithmetic modules: floating point, SHA-256, Keccak, X25519 and the polynomial transform.
  - We also read every comparison of two signals outside the arithmetic modules.
- **A check that is repeated inside another expression can be missed.** We compared the gates of each listed net's expression with the rest of its unit, as the source writes them, and read every match. This finds a repeated check only if it is written the same way or with both sides inverted. We also read every expression at a port whose name sounds like a second copy.
- **`equal` looks at each module alone.** It can't see two copies in two different modules, or in two instances of one module. The AES pipes in `ergo_kv_ks` are such a case, and we found them only by reading. It doesn't look at nets either.
- **Some items have no second copy in their module.** `list.tsv` says so for 40 nets and 51 registers. We read each of them in the source. They are checks, single decisions, counters and one-word codes. The settings keep the gates of these nets in modules of their own. The count checks that these modules are there.
- **Six registers in `ergo_kv_attn_guard_state` are second copies of registers in `ergo_attention`.** The list names the first copies, but the count can't compare across the two modules. It only checks that the guard module still exists in `ergo_attention` and that its own registers are all there. In the same way, the second copy of `adm_a` in `ergo_controls` is `adm_b` in `ergo_ctl_gates`.
- **Gates in front of two copies can still be shared.** The source itself derives some pairs from the same signals. In 42 pairs of register bits, one gate feeds both copies. They are in the erase sweeps, the erase hold, the key derivation, the encryption cores, the two AES pipes, the root check, the control block and the ring sequencer. An upset in that gate changes both copies alike. In 64 of the 314 pairs, more than half of the gates behind the second copy also stand behind the first. `list.tsv` has the number for each pair. No setting can change this, because the source itself builds both copies from these gates.
- **In five pairs of codes, one or two gates make all changing bits of a code.** They are `done_token` in `link_entropy_source`, `tok_a_d` in `ergo_kv_digest`, and `chk_a`, `bt_a` and `go_a_d` in `ergo_kv_path`, each with its second copy. An upset there can change most or all of these bits together, so the code itself may not show it. Only the second copy does.
- **The vector path is reduced to its ports and its one checked sweep.** Yosys can't elaborate its arithmetic in reasonable time. `copies.py` stops if it ever contains another mark.
- **The copies are counted in mapped cells, not in a layout.** Placement, clock tree and scan insertion come later and can merge or move cells. No fault was injected into these cells.
