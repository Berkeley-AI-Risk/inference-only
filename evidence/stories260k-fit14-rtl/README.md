# Inference-only theorem for the greedy stories260K source RTL

ACL2 proves that the staged SystemVerilog supplied to Gowin for fit14
satisfies the inference-only contract from the first effective reset edge.
From arbitrary prior service state, the first sampled reset produces idle TX and one reset
record. Every finite binary reset and UART RX history thereafter has the same
TX sequence and ordered work effects as the ACL2 reference service under
`tp-v2-matches`. The result covers repeated STEPs, malformed packet traffic,
reset or CLEAR during a STEP, and histories that stop mid-operation. Every
committed token agrees with fresh greedy inference on the pre-commit tape.

`SV::STORIES260K-RTL-INFERENCE-ONLY` states the theorem at the service pins.
`SV::STORIES260K-RTL-BOARD-INFERENCE-ONLY-FROM-THE-FIRST-RESET-EDGE` lifts it
through the source board boundary under the clock and input assumptions below.
The V2 observer reads the elaborated RTL's UART bit, enables, addresses, data
and arithmetic transitions. On an edge whose reference effects are all reads,
V2 permits a repeated use of an operand to share an earlier matched read
from that batch. It matches other effects exactly.
[Top-level ACL2 statements](source-inference-only.lisp)

The proved source is the 25-file fit14 project in the qualified input
manifest. Staging instantiates the tape RAM in `service.sv` and
reconstructs the single W10 weight image used by `schedule.svh`.
The source and fitted-netlist proofs establish separate refinements of the
same V2 reference service. The source proof concerns the staged design
before synthesis. The fitted proof concerns the mapped design produced by
Gowin. Device-level claims also require evidence connecting the mapped
design to the configured device.
[Staged project reconstruction](prepare-project.py) · [Fitted theorem and proof guide](../stories260k-fit14/README.md) · [Replay the RTL proof](#replay)

### Board clock and input assumptions

The board theorem takes a digital core clock and qualified PLL lock as
inputs and holds the vendor global set/reset (GSR) released. It covers either
initial clock phase and every finite history of binary button, qualified lock
and RX samples. The boundary starts from the parsed declaration values
`lock_sync=2'b00`, `button_sync=2'b11`, and `service_rst_n=1'b0`.
These values guarantee that the first two rising service edges sample reset.
The service itself can start in any state. The boundary advances the button
and lock synchronizers on a rising edge and registers the qualified service
reset on the following falling edge. Each service input row supplies one
reset and RX pair for the low-clock evaluation and the rising edge.
Pulses entirely between rising
edges that violate this input model fall outside the theorem's scope.
PLL behavior, clock timing, and analog behavior at sampling edges are
outside the digital model.
[Parsed initializers](source-declarations.lisp) · [Boundary trace](source-startup.lisp) · [Service clock model](source-machine.lisp)

The replay authenticates the 25-file staged project using the qualified
[project manifest](project/inputs.json). It prepares
the inputs consumed by the RTL elaborators and the model-image reader. It checks the
lowered PLL parameters and the prepared vendor primitive models against
the released proof inputs. The proof uses the corrected ACL2 8.7 VL/SV
translation. For the symbolic tape checks, ACL2's FGL uses CaDiCaL 3.0.0
with LRAT checking.

## What ACL2 checks

- ACL2 inventories the memory declarations across the elaborated service hierarchy and checks the compiled next-state equations. Delayed copies of fixed ROM inputs depend only on their corresponding configuration input. Every mutable memory state has an indexed update and a matching write-enable, address, and data contact in the observer. The exact inventory consists of 14 scratch arrays, 64 K/V RAM bit planes, and one tape RAM. The memory transition proofs below connect those contacts to the actual writes and word preservation. [Memory write-port coverage](source-write-coverage.lisp)
- [Reset qualification](source-startup.lisp) derives the service pins from the [parsed declaration initializers](source-declarations.lisp) and the source boundary over every finite binary history of button, qualified PLL lock and RX, with either initial clock phase. The service samples reset on its first two rising edges.
- [UART startup](source-tx-startup.lisp) follows the source board, boundary, service and TX port connections to the elaborated UART registers. A rising clock under reset, or an actual falling reset edge while the clock is low, establishes idle TX for arbitrary prior transmitter data.
- [Tape writes](source-tape.lisp) derives write enable, address and data at the source tape RAM. A decoded CLEAR suppresses a write even during a busy STEP. The [storage proof](source-tape-storage.lisp) follows these pins into the actual `tape_ram` instance. At the terminal control state with length 128, word-address bit 7 reaches physical address bit 10. The rising edge stores the nine-bit winner in slot 128, preserves every other word in the 2,048-word RAM, and holds the previous read output. This result assumes the specified terminal cursor, a binary prior RAM image and a nine-bit winner. The proof reuses the released word/frame argument for Gowin SDPX9B and derives the mode widths from the source instance and its [parsed initialization code](source-design.lisp).
- [Core work enables](source-core-gates.lisp) covers 52 source controls, including score and K/V memory reads and writes, scalar fetches, the weight and rotary requests, and the divider, root and exponential handshakes. Reset, cancellation, an idle core or a fault forces every listed control low for arbitrary four-state values on the remaining inputs.
- [ROM initialization](source-rom.lisp) reads the authenticated hexadecimal files in ACL2 and compares all 260,032 signed W10 weights, 1,024 signed rotary words and 4,097 exponential entries with the published model data. It also checks every 256-bit initialization parameter at the elaborated rotary ROM instance. [The synchronous W10 port proof](source-weight-read.lisp) establishes read and hold for every valid address and every initialized word array. The declaration check confirms that the core loads `weights.hex` into that array.

### The service execution used by the proof

[The machine book](source-machine.lisp) finds the service instance in the full board hierarchy and compiles its 2,183 assignments into 1,812 delay equations. On each input pair it evaluates the low clock phase, carries the resulting state into the rising edge, then carries that state into the next sample. Both observations on an edge come from this execution. Its 756 measured signals include the UART registers, core cursor, operand ports, RAM addresses and arithmetic handshakes.

[The configuration book](source-configuration.lisp) accounts for all 204 free inputs of the compiled service. Three are the clock, qualified reset and UART RX. The other 201 are fixed by the authenticated images and the memory primitive configuration. The book checks the exponential ROM initializer's four copy ranges, its distinct endpoint at index 4,096, the rotary INIT parameters and their bit order, and the modes of all 64 cache RAM instances.

On an enabled, in-range read, the compiled source returns the trained tensor value at the address reconstructed from its pins. ACL2 covers all 260,032 signed W10 coefficients, all 512 cosine and 512 sine entries, and all 4,097 exponential entries. For a released exponential request with CLEAR low, the source also asserts response-valid and clears response-fault, including at the separately stored endpoint. Previous response data may be unknown. For a binary operand on the 64-bit bus, ACL2 proves that the exponential ROM’s request index is its signed value clamped to 0 through 4096. The observer theorem compares the reported values with `tp-read` on the independently loaded trained tensors. [Weight port](source-trained-weight-port.lisp), [rotary port](source-trained-rotary.lisp), [exponential port](source-trained-exponential.lisp), [exponential request index](source-exponential-clamp.lisp), and [observed ROM reads](source-observed-rom-data.lisp)

[The reset theorem](source-reset.lisp) proves that on **every** sampled reset edge, all 571 monitored work enables are low before the rise and the UART drives high after it. The [configured-board corollary](source-configured-edges.lisp) applies this result to the qualified reset history and proves that clocking the service always uses the same four trained ROM vectors. The 571 enables include each of the 388 scalar operand capture enables and both enables on each of the 64 K/V RAM instances. The result holds for arbitrary earlier machine state, including when reset interrupts a computation.

### Following commands through the source machine

The [projection proof](source-projection.lisp) compares a component's equations with the signals sampled from the compiled service. It represents each four-state bit by two Boolean functions and checks them under the same symbolic inputs. The [successor proof](source-successor.lisp) carries the low-phase state into the rising edge before comparing register updates. Both comparisons allow X and Z values.

- **UART reception.** After the compulsory reset, the eight measured receiver registers decode to the reference UART state at every rising edge of every finite binary reset/RX history. This includes the published byte, both synchronizer stages, the receiver mode, its bit position and its counters. The initial machine state can be arbitrary. The proof reads the receiver registers from the configured source trace and runs the published `tp-rx` independently. [Receiver history](source-rx-history.lisp)
- **Command and response circuits.** On every edge, the actual packet dispatch, five parser registers, response kind and token, tape and cache lengths, serializer state, and both UART units obey the equations extracted from their source modules. The [clock-to-clock proof](source-register-carry.lisp) also shows that the serial and cursor registers carry their values into the next released sample. The [reset proof](source-reset-registers.lisp) identifies the reset values of all 35 service, cursor and UART registers. [Serial interface](source-serial.lisp)
- **Tape writes.** The full service trace supplies the RAM write enable, address, data, decoded CLEAR and completion signal. For binary control fields the write enable is high exactly on an accepted APPEND or core completion. Completion selects the winner and APPEND selects the supplied token. The physical word address is the current tape length. At a reachable completed STEP, the cached commit theorem identifies the winner as the fresh greedy token. [Tape signals on the service trace](source-tape-edges.lisp)
- **Core control.** The source program counter and position select the reference opcode, loop bounds, block endpoints and trained-weight mode at all 104 instruction sites and all 128 positions. The full service edge also updates the ten cursor registers according to the decoded controller and measured arithmetic handshake signals. The running trace proof establishes the arithmetic contacts on every reachable uncancelled clock. [Instruction decoding](source-decode.lisp) and [cursor transition](source-controller.lisp)
- **Storage enables.** Each of the 388 scalar operand-capture enables agrees with its bank's fetch signal. For the 64 K/V bit-plane RAMs, each of the 128 enables agrees with the corresponding read or write request and the high bit of its address. The proof checks these equations for every value of the other signals, including four-state values. [Measured enables](source-gate-edges.lisp)
- **Scratch memory behavior.** For each of the 14 ordinary scratch arrays, the proof follows the measured source address, enable and data ports through the compiled edge into the next packed memory and registered read output. On an enabled in-range read it returns the previous word, including when the same edge writes that address. A write changes only its addressed word. These results permit arbitrary four-state initial memory. [Compiled array equations](source-scratch-memory.lisp) and [word-level theorem](source-scratch-words.lisp)
- **Operand order and bank requests.** At every valid instruction site, the four arithmetic argument buses select the published instruction’s operands in order, including immediates and sign extensions. Given a binary age, running flag and store strobe, the scalar fetches, array enables, tape and trained-ROM requests match that instruction’s scheduled accesses. The running state invariant establishes that those addresses carry the reference data. [Operand selection](source-issue-operands.lisp) and [bank requests](source-bank-access.lisp)
- **Addresses and scalar writes.** The proof reads 36 address buses from the same service execution, including the W10 address and the rotary primitive's address pins. At each of the 104 instruction sites, for counters and operands in the reference address domain, the active reads and writes select the reference addresses. This covers the embedding row, clamped exponential index and the rotary address in primitive address units. The nine scalar registers store into the destination selected by the instruction and hold each other stored value. [Address theorem](source-reference-addresses.lisp) and [scalar registers](source-scalar-registers.lisp)
- **Square root and division.** For each unit the proof samples request-ready before the rise and every state register after it. Those samples obey the source unit’s equations even with four-state internal values. With inputs and state in their declared binary ranges, they implement one step of the independent integer recurrence, including reset, cancellation and fault handling. The proof compares differently structured expressions for the root fault bit and the W10 address using LRAT certificates rechecked in ACL2. The reached-slot proof establishes the requests and consumption at the scheduled ages. [Arithmetic recurrence](source-arithmetic-recurrence.lisp), [additional source probes](source-internal-ports.lisp), and [checked comparisons](source-checked-projection.lisp)

- **Fast arithmetic and multiplication.** When the fast ALU issues, operands used by that opcode suffice to determine its result. Stale register contents and unused operands may be unknown. The selected operation returns its reference value modulo the 64-bit datapath, including the comparisons that update the best logit and winner. The trained multiplier computes the signed W10 by A16 product. On typed inputs the general product register selects its signed product at age 3, the accumulator adds or subtracts at age 4, and writeback selects the instruction’s result bus. [Pipeline equations](source-fast-pipeline.lisp) and [arithmetic values](source-fast-values.lisp)
- **Key and value cache.** For all 64 configured bit-plane RAMs, the primitive receives its core address and assigned result bit. An enabled read returns the old bit at that address, including on a simultaneous write. An enabled write changes only the addressed bit. These results allow unknown or high-impedance prior contents and require an in-range address only for enabled accesses. Bit 14 of an enabled address qualifies the corresponding physical half. The read selector captures that bit on a fetch and holds between fetches. The operand multiplexer assembles the sixteen output bits from that half and agrees with the observer whenever the word is known. The cache contents, plane outputs and half selectors carry into the next low-clock sample with reset released. [Cache primitive proof](source-cache-planes.lisp) · [Plane enables and selector](source-cache-plane-ports.lisp) · [Cache operand assembly](source-cache-operand-assembly.lisp)

  The cache history induction follows an individual address and bit plane through any released clock sequence with in-range enables and enabled addresses. At the end of that sequence the stored bit comes from the latest physical write to the address, or from the start of the sequence if there was no write. The source and reference also select the same cache reads and writes on each matching running edge. ACL2 checks that the two cache-copy sites and two attention-product sites are the only instructions that access either bank and that each such access is in range. [Cache state transition](source-cache-plane-state.lisp) · [Last physical store](source-cache-store-history.lisp) · [Running ports](source-running-cache-ports.lisp)

  Along an uninterrupted running prefix with correct retirements, each bit of a logical cache key agrees with the reference once the key has been written. Agreement for untouched keys is carried forward from the start of the prefix. The proof uses the complete bank, layer, time and coordinate to identify the same word in the source and reference. [Cache agreement through retirement](source-running-cache-storage.lisp)

  Fetching such a written key and waiting one clock delivers the exact encoded reference word on `kc_q` or `vc_q` at the issue sample. The reached-cache proof derives those fetch and wait controls and follows sign extension onto `arg2` at PC 43 and PC 51. It uses the earlier retirement at the selected key and the signed 16-bit width of the reference operand. The numerical proof establishes that width on every legal source coordinate for both products, because the intervening reference operations preserve the ingested cache word. [Cache fetch through operand issue](source-cache-fetch-issue.lisp) · [Attention multiplier operand](source-attention-cache-operand.lisp) · [Reference cache widths](source-model-attention-cache-widths.lisp)

  The first reference plan schedules a store for every cache key within the tape. During uninterrupted reference execution, a scheduled store leaves the remaining plan only when it retires. At each attention product, the remaining plan has no store to its causal cache key. The first-STEP trace theorem uses those facts to show that every reached attention cache read has an earlier retirement to its exact key. [Reference cache schedule](source-reference-cache-schedule.lisp) · [Reached first-STEP cache reads](source-first-step-cache-reads.lisp)

  Combining those results, ACL2 proves that on the third clock of each reached attention product on an uninterrupted first STEP, the source multiplier receives the signed reference cache operand. The trace assumes earlier instructions retired correctly. [First-STEP cache operand at issue](source-first-step-attention-cache-argument.lisp)

### From the pins to V2 records

The [source observer](source-observer.lisp) takes the low and high samples of each edge from the configured RTL execution. It emits the UART TX level and the ordered read, issue, write and invalidation events. It reconstructs operand order and destination selection from the source muxes. It tracks the launch edge that owns each computation and the addresses fetched for its current instruction. Its inputs are the source state and pin history. [Measured storage accesses](source-observed-accesses.lisp)

The [reset-record theorem](source-observer-reset.lisp) proves that every reset edge emits exactly `(((:uart-tx . 1)) ((:reset)))` and clears the observer’s owner, for arbitrary preceding state and activity. This includes the first effective reset. ACL2 also checks the complete published `tp-v2-matches` predicate for every finite history in which reset stays asserted and RX can vary. The same observer also satisfies the full V2 relation for any sequence of resets and released clocks with RX held high whenever reset is released. The proof derives 58 stable register values from the compiled RTL, proves that each reset establishes them from arbitrary state, and proves that each released idle clock preserves them. TX stays high. The observer records only the reset events. [Idle-line invariant](source-idle-invariant.lisp) and [idle-line history theorem](source-v2-idle-history.lisp). [Reset histories](source-v2-reset-history.lisp)

The raw-board observer starts on the first actual rising edge, with the button, PLL-lock and RX values supplied by that history. Either initial clock phase is allowed. ACL2 proves the first reset-edge RX value can change only a saved copy of the input pad. The following low clock phase overwrites that copy before it can affect any sampled state or contact. Consequently either first RX value yields exactly the same V2 records on the entire remaining history. This connects all the post-reset results below to the board pins without inserting a clock or assuming RX initially high. [First-edge independence](source-reset-rx-independence.lisp) and [board V2 theorems](source-board-v2.lisp)

A later sampled reset can interrupt any computation. Starting with arbitrary registers, memories, reference state and observer history, the reset edge and every subsequent command edge before the next accepted STEP satisfy V2. On the real board, if an input history is split at such a reset, the complete trace passes V2 exactly when its earlier prefix passes. Thus reset recovery introduces no arithmetic assumption about the interrupted instruction, and any discrepancy before the reset still counts. [Reset and command recovery](source-v2-reset-recovery.lisp)

### Command traffic before the first accepted STEP

Starting at the compulsory reset, the configured source satisfies the published `tp-v2-matches` predicate for every finite binary reset/RX history in which the **reference service has yet to accept a STEP**. The hypothesis is computed from the external inputs and the independent reference parser. The theorem quantifies over arbitrary four-state power-up contents. It covers accepted APPENDs, exact token values and tape-write addresses, CLEAR, rejected STEP commands, malformed packets, ignored bytes during transmission, and resets that interrupt reception or a reply. On every edge it checks the actual transmitted bit and all observed effects. ACL2 proves the core performs no model reads, writes or arithmetic while service commands are being handled. [Command-prefix theorem](source-v2-command-prefix.lisp), [core enables](source-parked-core.lisp), [tape ports](source-parked-tape.lisp), and [packet fields](source-parked-packet.lisp)

On the **first accepted STEP**, the core reads the first token of the reference tape. For every history before that STEP, ACL2 proves that each occupied tape address contains the corresponding APPEND token. CLEAR and reset discard the logical tape, so old RAM contents may survive at unused addresses. If the launch and following clock both sample reset high, the service asserts the physical read enable at address zero, and the core receives that token on the following rising edge. Both RX samples are arbitrary. The proof permits unknown power-up contents in every tape word. [RAM word semantics](source-tape-readback.lisp), [APPEND history](source-tape-command-history.lisp), and [first STEP fetch](source-first-step-fetch.lisp)

### The first STEP and its clock count

The complete V2 comparison holds through the launch edge itself. The physical TX pad is high and the observer records no read, issue, or write on that edge. The service busy transition gives the observer the same owner as the reference, namely the number of the rising edge that accepted STEP. For any further inputs, the V2 comparison resumes on the actual post-launch state with that owner. [Launch record and history theorem](source-v2-step-launch.lisp)

The V2 comparison also holds through the first compute edge. The TX pad stays high. The only observed effect is a read of tape slot zero, owned by the STEP and carrying the first token on the independent reference tape. The proof checks the RAM enable, packed address and data at its pins, excludes a concurrent write or arithmetic issue and retains the read for the following issue record. This holds for every preceding command history that reaches a first STEP, with reset released and arbitrary RX on the launch and fetch clocks. [Physical tape observation](source-observed-tape-word.lisp) and [V2 through the first read](source-v2-first-read.lisp)

The first instruction copies that token into the core. Counting from the first rising edge after STEP, the tape output holds the token on clock 1, the arithmetic result register holds it on clock 3, and the destination register `token_q` holds it on clock 8. ACL2 follows the value from the independent tape through all eight clocks. The only assumptions after launch are that reset stays released and each RX sample is a bit. The proof allows arbitrary four-state power-up data and checks the source mux and register updates with eight ACL2-verified LRAT certificates. [First token writeback](source-copy-slot.lisp)

The full V2 comparison holds on every prefix of these eight clocks, including when the inputs come from the raw board pins. On clock 1 the observer reports a tape read at slot zero. On clock 3 it reports the COPY issue with that same address, token and destination. On clock 8 it reports the write to `token_q`. All three events carry the launch edge as their owner. The other five clocks have empty event lists, and TX stays high on all eight. An additional ACL2-checked LRAT certificate rules out unrelated memory enables and iterative-unit activity on the same source transitions. [V2 through the first instruction](source-v2-first-copy.lisp)

The next 64 instructions load the embedding vector for that token. Coordinate `i` is in word `x_mem[i]` by compute clock `8 + 8(i + 1)` and remains there through clock 520. ACL2 proves that the signed value in each of the 64 physical scratch words at clock 520 equals the independent model’s trained `emb[0, token, i]` entry. The proof follows the fetched token, the ROM address `64 × token + i`, the signed ten-bit coefficient, and the physical sixteen-bit write. It applies for every accepted first STEP with reset released and arbitrary RX throughout. [Embedding storage theorem](source-embedding-history.lisp)

**The full V2 trace matches through the embedding loads.** The theorem starts at the first rising edge that samples reset low. It covers the command history, the first accepted STEP, the token copy and any prefix of the 64 embedding loads. RX may vary on every compute clock while reset stays released. The proof derives the slot conditions from those inputs. In each eight-clock embedding slot the measured events are the token read on clock 1, its trained coefficient read on clock 2, the issue with both source addresses and the immediate index on clock 3, and the signed scratch write on clock 8. TX stays high throughout the computation. The raw-board corollary includes button and PLL-lock qualification and either initial clock phase. [Raw-board and service theorems](source-v2-first-embedding.lisp) · [Slot induction](source-v2-embedding-slots.lisp) · [Physical observations](source-embedding-observation.lisp)

When the reference accepts its first STEP on a tape of length `n`, the RTL loads all ten controller registers with the entry state for `tp-plan(0, n)`. The proof derives this directly from the configured circuit and the preceding pin history. The reference plan requires `284832 + 2656040 n + 6080 n(n − 1)` compute clocks. For example, it requires 2,940,872 compute clocks for one token, beginning after the launch edge. [STEP entry theorem](source-step-schedule.lisp)

ACL2 also proves that each released compute clock advances the reference instruction and its age by one model clock and decreases the remaining count by one, provided CLEAR, `bad_issue`, and `bad_result` are low on that clock. This holds for arbitrary finite sequences up to and including the first DONE. The running and top-level theorems derive these premises on reachable compute clocks and identify their results and effects. [Running controller theorem](source-running-schedule.lisp)

On every uninterrupted, fault-free clock from the first accepted STEP through at most its completion, the measured opcode, live, issue, store and bank request pins agree with the instruction and slot age of the running reference. The bank requests cover scratch, K/V, scalar reads, weights, rotary, tape and exponential lookup. ACL2 also checks that the sampled program counter and loop indices select the same transaction as the reference interpreter at all 104 sites. The transaction computes its arguments from reference memory. The first square-root slot also has a reachable physical read and writeback proof below. The cached operand and retirement proofs cover the values at every reached site. [Instruction and bank-strobe theorems](source-running-instruction-strobes.lisp)

On that same run, each direct array read and each array destination in the current model transaction selects the corresponding physical address bus. This covers ordinary scratch arrays, K/V cache addresses and direct tape, weight and rotary reads. A separate check covers the extra ROM read in EMBED and LUT. Its measured address agrees once the physical token or signed lookup input equals the corresponding model operand. The proof allows unused registers and buses to contain X. [Physical addresses and running-history theorem](source-running-address-trace.lisp)

For the 14 ordinary scratch arrays, the proof follows those addresses into the actual memory. On a fetch clock the read register receives the previous contents of the reference-selected word. On a store clock only the reference-selected word changes, taking the low bits of the physical result bus. For any word after any such running prefix, ACL2 proves an exact criterion for agreement with the reference RAM. If the word has been stored, agreement depends only on whether the **most recent** physical write delivered the reference bits. Until the first store, agreement depends on the starting contents. For every ordinary operand that the first run actually reads, ACL2 proves a store to that address has already occurred. At the fetch edge the physical read register contains the reference operand bits if and only if the latest physical store to that word delivered the reference bits. [Scratch port theorem](source-running-scratch-ports.lisp) · [Last-store theorem](source-running-scratch-history.lisp) · [Every fetch has a preceding store](source-scratch-defined-before-read.lisp)

For the nine named scalar registers, ACL2 follows each fetch back to the physical result bus on the **most recent store to that register**. On any uninterrupted, fault-free first run, every fetched scalar has already been written. Arbitrary startup contents therefore cannot supply that operand. ACL2 also proves that every scalar operand and destination value in the reached reference transactions fits its actual signed register width. When the most recent physical store supplied the reference bits, the signed value sampled by the source observer equals the full reference integer. This includes the token, denominator and winner registers. Proving the producing instruction supplies those bits at every site is still necessary. [Register selection](source-running-scalar-ports.lisp) · [Store history](source-running-scalar-history.lisp) · [Read after a defining write](source-scalar-defined-before-read.lisp) · [Signed values on the trained model](source-running-scalar-values.lisp)

At each of the four arithmetic argument positions, ACL2 traces a selected scalar or ordinary scratch operand from its defining write through fetch to its issue bus two clocks later. The measured fetch register and issue bus decode to the exact reference integer on the first uninterrupted STEP. This includes multiple uses of one fetched word. ACL2 derives the scratch range from the aligned trained program and the source port width. A separate proof follows literals and loop indices to their own buses with the reference 64-bit encoding. [Stored operand delivery](source-reached-argument-delivery.lisp) · [Exact fetch and issue payloads](source-first-step-stored-payloads.lisp) · [Literal and index arguments](source-running-immediate-arguments.lisp)

At either fetch age of an aligned instruction, the source has no write or issue event, and neither machine commits. ACL2 checks that the observer follows the program's operand order at all 104 sites. When the physical read rows supply the reference batch, the observer's first-use ordering satisfies V2, which allows a repeated use of the same address and value to share the physical fetch. On the first uninterrupted STEP, ACL2 proves that the source observer's complete list of local read rows equals the reference list. Each of the nine scalar and 14 ordinary scratch read ports reports the exact reference address and signed value when requested, and emits no row otherwise. ACL2 also checks that any two explicit operands sharing a read bank in the same instruction name the same storage key. The tape observer reports exactly the read requested by the reference token-copy transaction, with the current position and its pre-edge token. ACL2 proves that the observer reports no tape read on other clocks of that STEP. The full fetch theorem still has to account for the trained ROMs and K/V cache. [Fetch observer and V2 theorem](source-fetch-observer-order.lisp) · [Local read rows](source-first-step-local-read-rows.lisp) · [Tape read rows](source-first-step-tape-read-rows.lisp)

For the first **1,048 compute clocks**, those internal conditions follow from the input history alone. After any first accepted STEP, let reset stay high and let RX take either value on every clock. At every prefix through clock 1,048 the ten physical controller registers agree with the reference schedule and the remaining clock count is exact. This covers the tape-copy slot, 64 embedding slots, the accumulator clear, 64 square-accumulate slots and the bias operation. Clock 1,048 ends at the entry to the first square-root instruction. The UART needs at least 1,872 released clocks before it can expose another byte after launch, so no intervening serial input can produce CLEAR in this interval. [Opening-clock theorem](source-opening-clocks.lisp)

**The full V2 trace matches through compute clock 1,176**, when the first square root is written back. On every prefix, ACL2 compares the physical TX bit and the ordered events with the independent service, including the instruction owner, read addresses and values, issue operands, and written address and value. For each square, the source fetches one scratch word and uses it twice at issue, as the V2 read rule permits. During the 128 square-root clocks, the observer records one denominator fetch, one engine launch and one result write. All three belong to the accepted STEP. TX stays high throughout that slot. The theorem starts at the first rising edge that samples qualified reset low, allows arbitrary four-state initial contents and either starting clock phase, and permits arbitrary RX while reset stays released during computation. [Raw-board theorem through square-root writeback](source-v2-first-root.lisp) · [Physical square-root events](source-root-observer.lisp) · [Earlier normalization events](source-v2-first-normalization.lisp)

At clock 1,048, let `x[i]` be the signed trained embedding of the first token on the command tape. ACL2 proves that the source register `ss_q` holds the sum of `x[i]²` over all 64 coordinates, and `den_q` holds exactly `10737 + 256 * ss_q`. This value is positive and fits the 48-bit register. The proof starts at reset with arbitrary service state, permits either RX value at every clock, and follows the clear, each scratch read, both multiplier inputs, the accumulator, and the final register write. It ends as the controller enters the square-root instruction. [Source register and operand equations](source-normalization-wires.lisp) and [first normalization history](source-first-normalization-history.lisp)

The first square-root slot occupies clocks **1,049–1,176**. On every released RX history after the first accepted STEP, ACL2 proves that the square-root and divider units enter this slot with their reset contents. The denominator fits the 45-bit request pin. At clock 1,175 the physical square-root unit holds the reference integer square root with valid high and fault low. At 1,176 the core writes that value back to `den_q` and advances to the next instruction. The proof derives the handshake from the unit’s registers on each edge. It also checks the fetch, operand, and writeback wiring at all three square-root instruction sites. [Reset through slot entry](source-slow-unit-startup.lisp) · [Square-root wiring](source-root-slot-wires.lisp) · [First square-root execution](source-first-root-history.lisp)

On an uninterrupted, fault-free first-run prefix, ACL2 now proves that the **reference** radicand at every square-root site fits the source unit’s 45-bit input and that every reference divisor is positive and fits 64 bits. This covers all three square-root sites and all 17 divide sites, including divisors computed by normalization, attention and SwiGLU. The proof uses the measured controller coordinates to identify the reached numerical transaction. The [trained-coordinate theorem](source-running-divisor-delivery.lisp) identifies the complete reached reference transaction from the physical loop counters and the trained model’s computational prefix. [Reached operand ranges](source-running-slow-operand-ranges.lisp)

At all 12 division sites with a literal denominator, the physical divider request bus carries the reference integer on every such running prefix. At the other five sites, ACL2 follows the divisor from the last write to its storage location through the fetch and the intervening clock to the divider input at issue age. The three normalization divisions use the 48-bit denominator register, attention uses the addressed 40-bit head sum, and SwiGLU uses the 64-bit accumulator. Every fetch has a preceding store. When that store delivered the reference bits, the divider receives the exact positive integer. The physical-store hypothesis can now be discharged from the results of the preceding instruction retirements, as described below. [Divider request wiring](source-running-divider-inputs.lisp) · [Fetch and issue clocks](source-divider-intake.lisp) · [Last store through physical request](source-running-divisor-delivery.lisp)

For the accumulator clear, square-accumulate and bias operations at all three normalization sites, ACL2 checks every monitored enable. Given a running slot and idle iterative units at the start of the edge, the square reads one scratch word and one sum on its fetch clock. The bias reads only the sum. Each slot issues once and writes its selected destination on its final clock. The proof checks the 48 individual sum-operand capture enables and both cache-bank planes. For the first normalization, ACL2 reconstructs the exact observed record from these enables, the saved fetches and the numerical register invariant. A square uses the same fetched coordinate for both multiplier inputs. [Source record theorem](source-first-normalization-record.lisp) [Normalization work observations](source-normalization-monitor.lisp)

For later instructions, ACL2 reduces the arithmetic fault checks to the unit used by that opcode. Twelve of the fifteen opcodes progress even with unknown handshake signals. Division and square root require their respective ready signal on issue and a valid, fault-free result on store. The exponential lookup requires a valid, in-range, fault-free response on issue. [Selected arithmetic unit theorem](source-selected-unit.lisp)

For multiply, multiply-accumulate, and multiply-subtract, ACL2 follows the selected source operands from issue through the actual store strobe. The general multiplier uses its signed 47-bit and 33-bit inputs. A trained multiply-accumulate uses the signed 10-bit coefficient and 16-bit activation. On the first seven clocks there is no store. On clock eight the enabled result bus carries the low 64 bits of the original `tp-value`, and its signed interpretation equals that value whenever the result fits. The slot theorem assumes the measured live flag, opcode, age and lane select. Only the issue clock requires the selected input operands to equal the model operands and fit the lane. The prior multiplier and accumulator registers may contain arbitrary four-state data. [Product slot and enabled writeback](source-product-slot-history.lisp)

The three square-root and 17 divide sites have a **whole-instruction theorem**. Consider any such instruction reached on the first STEP after an uninterrupted, fault-free prefix with correct earlier retirements. ACL2 derives both arithmetic units’ idle state and register widths at instruction entry by induction over that prefix. With reset released and no physical or reference CLEAR, the selected unit accepts the reference operands on clock 3. On clock 128 the core asserts its store strobe with the encoded reference square root or rounded quotient, and both units are idle again. The theorem covers every prefix of the instruction, either RX value on each clock, and unknown values on unselected inputs to the result multiplexer. [Reached instruction theorem and entry-state induction](source-reached-iterative-entry.lisp) · [Unselected unit](source-inactive-iterative-unit.lisp) · [Writeback](source-iterative-clock-writeback.lisp)

The same induction step now covers **34 of the 50 fast instruction sites**. Each uses scalar registers, literals or loop indices. If earlier instructions retired correctly, the selected physical operands on clock 3 equal the reference integers. The result register retains the issued value until clock 8, when the core retires the reference result. The proof allows arbitrary RX and covers every prefix of the instruction while reset stays released and neither the hardware nor the reference decodes CLEAR. An ordinary fast instruction using scratch memory also satisfies this conclusion when its selected scratch values fit their signed storage widths. [Issue and writeback wiring](source-short-arithmetic-wires.lisp) · [Eight-clock execution](source-short-instruction-slots.lisp) · [Operand delivery](source-fast-operand-delivery.lisp) · [Reached instructions and the list of 34 sites](source-reached-fast-instructions.lisp)

Six more fast sites have the same guarantee for operands in scratch memory. The two cache-copy instructions read the signed 16-bit key and value produced by the model’s projection and rotation blocks. The attention difference reads its 48-bit head maximum and 40-bit score. The three winner-scan instructions that read logits get the reference logit for the selected vocabulary index. That value fits the 40-bit scratch word at all 512 indices. On clock eight each site retires the reference result, given correct earlier retirements on the uninterrupted first STEP. [Cache copies](source-reached-cache-copy.lisp) · [Attention difference](source-reached-attention-difference.lisp) · [Winner scan](source-reached-winner-scan.lisp)

Both residual additions and the SwiGLU magnitude and sign-selection instructions also retire the reference result after correct earlier retirements. The two residual add sites receive the signed 16-bit activation and projected output from the reached numerical row. The gate remains a signed 16-bit value through each prefix before the row’s final gate write. These range facts justify sign extension from the physical scratch words at the issue clock. [Residual inputs](source-model-residual-inputs.lisp) · [SwiGLU inputs](source-model-swiglu-inputs.lisp) · [Reached execution](source-reached-residual-and-gate.lisp)

At PC 46 the attention head maximum initially holds the sentinel `−2^40`. The proof bounds every intermediate maximum in its signed 48-bit bank and the rescaled score in its signed 40-bit bank. It follows both words through fetch to the comparison and proves the source retires their reference maximum. [Numerical bounds](source-model-attention-maximum.lisp) · [Reached comparison](source-reached-attention-maximum.lisp)

For multiply, multiply-add and multiply-subtract, ACL2 derives from the live instruction which physical multiplier is selected. Once the selected words arrive on clock three and fit the lane, it follows them through the actual multiplier and accumulator registers to retirement on clock eight. For ten sites ACL2 also proves those input conditions from the trained computation and earlier correct retirements. PCs 4, 61 and 92 form normalization radicands. PCs 7, 64 and 95 scale normalization intermediates. PCs 78, 79 and 81 compute SwiGLU products. PC 44 rescales the reached signed 40-bit attention dot product by 11,585. [Multiplier selection](source-running-product-controls.lisp) · [Register timing](source-running-product-slots.lisp) · [Operand delivery](source-stored-product-slots.lisp) · [Normalization and gate products](source-reached-normalization-gate-products.lisp) · [Attention rescaling](source-reached-score-product.lisp)

At PC 49 each head starts with a zero sum. Each preceding time index adds a positive trained lookup value of at most 2^30. The theorem derives the 40-bit running sum and 32-bit probability that the two physical banks present to the adder. [Head-sum bounds](source-model-head-probability-sum.lisp) · [Reached addition](source-reached-head-probability-sum.lisp)

ACL2 proves that all eleven sites with an explicit weight reference fetch the right coefficient from the source RTL ROM and sign-extend it onto the selected operand bus on clock three. The seven layer projection multiply-adds also get their trained signed 16-bit activation and signed 40-bit partial dot product. Each projection row starts at zero, earlier rows leave the inputs and the current accumulator intact, and any prefix of the current row fits the accumulator bank. The three RMS gain multiplies read signed 16-bit activations and signed 10-bit coefficients through the general multiplier lane. At PC 99 the tied-embedding logit multiply-add receives its signed 40-bit partial dot product and signed 16-bit input from the final RMS normalization. These eleven sites all retire the reference result on clock eight. [Trained-weight delivery](source-reached-trained-weight-operands.lisp) · [Projection bounds](source-model-projection-prefix.lisp) · [Projection retirement](source-reached-projection-products.lisp) · [RMS gain retirement](source-reached-rms-gain-products.lisp) · [Tied logit retirement](source-reached-tied-logit-product.lisp)

At the eight rotary product sites, PCs 22–25 and 30–33, ACL2 follows the cosine or sine request selected by the running reference transaction to the configured source ROM. The ROM reads on the first clock and holds through the second. The third clock presents the signed 16-bit trained coefficient on its selected 64-bit argument bus. ACL2 also follows the query or key operand and the partial product used by multiply-add and multiply-subtract. Every prefix of the instruction progresses correctly, and clock eight retires the reference result on an uninterrupted first STEP after correct earlier retirements. [ROM timing and register carry](source-rotary-operand-register.lisp) · [Reached coefficient delivery](source-reached-rotary-operands.lisp) · [Operand bounds](source-model-rotary-product-inputs.lisp) · [Rotary retirement](source-reached-rotary-products.lisp)

At the three RMS square-accumulation sites, PCs 3, 60 and 91, the original scan preserves the selected signed 16-bit activation and keeps its partial sum in the signed 48-bit accumulator. ACL2 derives these operand widths on the trained execution and applies the ordinary stored-operand proof on the third clock and the product proof on the eighth. This covers every prefix of the instruction on an uninterrupted first STEP after correct earlier retirements. [RMS square-accumulation retirement](source-reached-rms-square-products.lisp)

At the attention dot-product site, PC 43, the trained query fits in signed 16 bits and the current score fits in signed 40 bits. ACL2 proves that the source combines those values with the signed key-cache word at issue and retires the reference result on the eighth clock. This covers every prefix of the instruction on an uninterrupted first STEP after correct earlier retirements. [Query and score widths](source-model-attention-score-widths.lisp) · [Score-product retirement](source-reached-attention-score-product.lisp)

At the weighted-value multiply-add site, PC 51, the partial sum contains exactly the terms for earlier causal times in the current head and lane. It fits in signed 56 bits, and the selected trained probability fits in signed 32 bits. With the signed value-cache word, these operands give the source multiplier its reference inputs and produce the correct retirement on the eighth clock after correct earlier retirements on the first STEP. [Probability and partial-sum bounds](source-model-attention-value-widths.lisp) · [Weighted-value retirement](source-reached-attention-value-product.lisp)

At PC 48 and PC 76, the scalar captured on the first clock reaches the exponential ROM on the second clock. The request uses the clamped reference index. On the third clock, the controller sees the trained ROM word, response-valid asserted, and both fault flags clear. ACL2 proves that each lookup retires the reference result on clock eight, for every prefix of an uninterrupted first-STEP lookup after correct earlier retirements. [Reference operand at request](source-reached-exponential-operands.lisp) · [Response at issue](source-reached-exponential-response.lisp) · [Lookup retirement](source-first-step-exponential-retirement.lisp)

Reset or CLEAR establishes a clear range flag and a fault-free, known response status. The block stays quiet through every pre-launch command and the edge that accepts the first STEP. During STEP, the request is asserted exactly on the second clock of an exponential lookup. The first-STEP induction combines that request control with the fetched-operand and trained-ROM proofs to keep the range flag clear across every permitted prefix with correct earlier retirements. [Extracted range equation](source-exponential-range-equations.lisp) · [Through first launch](source-exponential-before-launch.lisp) · [First-STEP invariant](source-first-step-exponential-range.lisp)

At PC 0, every occupied tape word still matches the reference throughout an uninterrupted, nonterminal first STEP. The copy reads the current token position on clock one, presents that word on clock three and retires it on clock eight. At PC 1, the embedding fetch takes the token from its latest correct store and uses it with the current coordinate to read the trained coefficient on clock two. The embedding retires the signed coefficient on clock eight. These proofs cover every reached token position. [Tape invariant](source-running-tape-contents.lisp) · [Token copy](source-reached-token-copy.lisp) · [Embedding](source-reached-embedding.lisp)

ACL2 checks every reached instruction on an uninterrupted first STEP, covering all 104 sites in the fixed program. An induction from the accepted STEP proves that for every prefix through completion, all retiring words match the reference, the measured core clocks are fault-free, and the physical DONE bits match the reference commit bits. The segment uses binary inputs with reset released while the reference STEP is running and the reference parser accepts no CLEAR. ACL2 derives the RTL’s internal CLEAR signal from those external inputs. If the STEP is still running, the next released edge asserts CLEAR exactly when the reference accepts the command. At completion, the physical winner pin equals the reference token exactly. The observed UART pin matches the reference through the commit clock and on each of the 11,705 released clocks that transmit the completion reply. Both transmitters are idle at the end of those clocks. Every released record in that reply also satisfies the full V2 rule. ACL2 checks that no model or tape access or arithmetic issue occurs on those clocks. It proves that the key and value cache agrees with the reference after every released prefix of the reply through the idle endpoint. At commit the RTL appends the winning token, preserves every prior occupied tape word, and matches the reference tape length and cache count. In the trace from reset, the commit record satisfies V2. Its only effects are the final signed write to `:best`, the winner read, and the tape write, in that order and all owned by the accepted STEP. The committed token equals a fresh greedy computation on the input tape. On that same edge the cached count equals the input tape length, and every key and value cache bit for those positions agrees with the reference RAM. [External-input theorem](source-first-step-clear-trace.lisp) · [Commit record and token freshness](source-first-step-commit-record.lisp) · [Cache contents at commit](source-first-step-commit-cache.lisp) · [Cache preservation through the reply](source-first-step-reply-cache.lisp) · [Completion tape theorem](source-first-step-commit-tape.lisp) · [Completion reply theorem](source-first-step-reply.lisp) · [V2 records during the reply](source-first-step-reply-effects.lisp) · [First-STEP UART theorem](source-first-step-uart.lisp) · [First-STEP winner theorem](source-first-step-winner.lisp) · [First-STEP arithmetic theorem](source-first-step-arithmetic.lisp) · [Unified slot theorem](source-first-step-slot-retirement.lisp) · [Iterative operand bounds](source-model-dividend-widths.lisp) · [Physical request](source-retired-slow-requests.lisp) · [Iterative slot induction](source-iterative-slot-trace.lisp) · [Attention multiplier operands](source-reached-attention-products.lisp)

On the first STEP, every released, uncancelled clock between issue and retirement satisfies V2. The record has idle TX and no effects. This covers reference instruction ages 3–6 for fast operations and 3–126 for division and square root. At age 7, ACL2 uses the measured program counter to distinguish an iterative clock from fast writeback. Across these ages, it checks the compiled source's monitored work enables and uses the reached arithmetic states to rule out unintended launches. The fetch, issue, and writeback clocks have separate proof obligations. [Interior compute records](source-running-middle-records.lisp)

Every nonterminal first-STEP retirement record satisfies V2. ACL2 proves that the observed write uses the reference destination and exact integer result, including the selected half and bit planes for a cache write. It rules out a simultaneous read, tape write, or arithmetic issue. For scratch destinations it identifies the RTL's transaction with the trained program transaction and checks that the program's bounds use the source ports' exact signed widths. Those bounds cover every scratch store and show that every selected reference scratch operand fits the corresponding read port at an aligned running coordinate. [Retirement records](source-running-retirement-records.lisp) · [Complete writeback and scratch width theorems](source-first-step-complete-writebacks.lisp)

After the first commit, the physical and reference command states agree even with a populated cache and with the completion reply in progress. ACL2 proves V2 for every finite command suffix up to the next accepted STEP, including the rest of the reply, APPEND, CLEAR, and reset. It also carries the matched parser, transmitter, and physical tape and cache counts to the end of the suffix. Every key and value cache bit still valid at the end of that suffix agrees with the reference. APPEND preserves those bits, and CLEAR or reset makes the cached prefix empty. [Post-commit command theorem](source-command-continuation.lisp) · [Cache preservation through commands](source-command-cache.lisp)

When the reference accepts the next STEP after that commit, ACL2 proves that the RTL loads the first uncached tape position and the last occupied position into the controller. The cached count is strictly below the nonempty tape length, so the first position fits the seven-bit port even at the context limit. All ten controller registers agree with the new reference execution plan and its computed clock budget. The launch record has idle TX and no effects, and the observer assigns ownership to the new STEP. The intervening command inputs may include reset and CLEAR. Every occupied tape word agrees with the reference through that command prefix. The receiver, parser, and transmitter agree at launch, and the first released compute clock enables the tape RAM read at the uncached position and returns its reference token. Both iterative arithmetic units meet their idle register invariants at the next launch. Every cache bit valid at launch still agrees with the reference. Given cache agreement at launch and a matched running prefix with correct retirements, ACL2 proves that a reached attention read gets the reference bits for its exact cache key. A key in the cached prefix uses the agreement at launch. A key for a newly processed position uses an earlier correct store in the current STEP. [Next STEP launch theorem](source-next-step-launch.lisp) · [Next STEP tape fetch](source-next-step-fetch.lisp) · [Arithmetic entry](source-next-step-ready.lisp) · [Cached STEP attention reads](source-cached-step-cache-reads.lisp)

At that launch the matched reference plan starts at the cached count, and its scratch definition analysis starts with empty marks. Every reached scalar or scratch operand has a defining write within the same STEP. Given correct retirements up to the fetch and no interruption on the intake clocks, ACL2 follows the bits from that write to the selected issue bus. At the two attention product sites it also proves that the exact signed reference cache word reaches argument two. The signed range comes from the original trained reference execution for the same input history. [Cached STEP operand theorems](source-cached-step-operands.lisp)

ACL2 proves correct eight-clock retirement in a cached STEP for each ordinary ALU instruction, all 13 products with local operands, and both attention cache products. The result applies to every prefix of those slots. It starts from a matched instruction boundary reached through correct earlier retirements, with reset released and no CLEAR during the slot. The token-copy slot uses a tape word known at launch. ACL2 establishes that agreement for every occupied word at the next accepted STEP after the first commit, and proves that the reference tape contains only nine-bit tokens after any binary pin history. [Cached arithmetic retirement](source-cached-step-local-arithmetic.lisp) · [Cached token copy and tape invariant](source-cached-step-tape-copy.lisp)

For all 20 divider and square-root instruction sites in a cached STEP, ACL2 proves that the exact reference operands reach the selected unit on the third clock. Every released prefix without CLEAR is fault-free when the earlier slots retired correctly and the selected unit was idle at entry. The complete 128-clock slot retires the reference word. With both units idle at entry, the unselected unit retains its registers throughout and both units are idle again at retirement. [Cached divider and square-root retirement](source-cached-step-iterative.lisp)

The same matched instruction boundary suffices for all 11 products that read an explicit trained weight. ACL2 follows the exact signed coefficient from its ROM address to the multiplier, combines it with the local operands, and proves the reference retirement word and fault-free execution for every released prefix without CLEAR. These sites include the three RMS gain multiplies, seven layer projection multiply-accumulates, and the tied output-logit multiply-accumulate. The eight rotary products also retire the exact reference word after selecting the signed coefficient for the current position and frequency. [Cached ROM product retirement](source-cached-step-rom-products.lisp)

For a cached embedding slot, ACL2 follows the reference token from its defining store to the trained ROM address and proves exact retirement of the addressed coefficient. For the two exponential sites, it proves the signed scalar gives the exact clamped ROM index on the second clock and the response gives the exact retirement word. The exponential slot proof assumes that its range and response fault flags are clear and the response-valid flag is binary at entry. [Cached embedding retirement](source-cached-step-embedding.lisp) · [Cached exponential retirement](source-cached-step-exponential.lisp)

ACL2 checks all 104 instruction sites against the exact program and combines the cached retirement proofs into one theorem. Starting from a matched instruction boundary, it proves fault-free execution for every released prefix before CLEAR, the exact word at retirement, and idle divider and root registers at the end of a complete slot. An induction over instruction boundaries carries these facts and the exponential-unit invariant from launch through every prefix of a cached STEP. [Combined cached instruction proof](source-cached-step-slot-retirement.lisp) · [Cached STEP induction](source-cached-step-arithmetic.lisp)

For a STEP accepted from a matched command state with matching tape and cache contents and idle arithmetic units, ACL2 derives the running invariants at launch. During a released prefix with no reference cancellation, it proves exact retirement results, physical DONE timing, and UART TX through the commit clock. It derives the RTL CLEAR signal from the reference parser and proves that on a reference commit the physical winner is the fresh greedy token on the input tape. On that edge the actual tape write appends that token, the occupied tape words and valid cache bits agree with the reference, and the command parser, transmitter, and arithmetic units are ready for the ensuing command phase. [Cached STEP from external inputs](source-cached-step-uart.lisp) · [Launch and physical winner](source-cached-step-launch-and-winner.lisp) · [Cached commit invariants](source-cached-step-commit-invariants.lisp)

ACL2 proves that each binary command edge preserves the premises of the next STEP until it is accepted. When the reference parser accepts CLEAR during a cached STEP, the actual edge reports exactly one invalidation, releases the owner, and restores those command premises with an empty logical tape and cache. A reset edge establishes the premises from arbitrary prior RTL state. Each accepted STEP then establishes the running relation, including the observed owner and the idle-TX launch record. [Command, reset, and CLEAR boundaries](source-cached-command-boundaries.lisp)

The cached commit clock satisfies the full V2 rule. The trace records the final scalar write, the winner read, and the tape write in that order, with the same owner as the accepted STEP. The physical winner equals the fresh greedy result, TX agrees with the reference, and the observer releases the STEP owner on this edge. [Cached commit record](source-cached-step-commit-record.lisp)

For every released, uncancelled clock between issue and writeback in a cached STEP, the record has idle TX and no effects. Each nonterminal writeback records the exact reference destination and signed result at the physical port width. These proofs include division and square root, and the scalar, ordinary scratch, and K/V destinations. [Cached interior and writeback records](source-cached-step-interior-records.lisp)

At a cached fetch, all nine scalar read ports and all 14 ordinary scratch ports report exactly the enabled reference address and signed value. An unused port emits no row. ACL2 establishes the values from the earlier writes in that STEP and proves they fit each source register. [Cached local fetch records](source-cached-step-local-read-rows.lisp)

On both fetch clocks of a released, uncancelled cached instruction, the physical UART stays idle and the observer emits no writes or arithmetic issue event. ACL2 also proves that each aligned compute clock is a fetch, issue, interior, or retirement clock according to its reference age. [Cached fetch controls](source-cached-step-fetch-controls.lisp)

On the token-copy fetch clock in a cached STEP, the tape RAM produces a single read row with the current reference position and its nine-bit token. All other clocks of the released, uncancelled computation emit no tape read row. [Cached tape fetch records](source-cached-step-tape-read-rows.lisp)

On a K/V fetch, ACL2 proves that the enabled half of the addressed cache bank reports the exact reference key and signed 16-bit word. The inactive halves emit no rows. The proof covers words already valid at launch and words written earlier in that STEP. [Cached K/V fetch records](source-cached-step-cache-read-rows.lisp)

At the eight rotary product sites, the first fetch clock reads the cosine or sine coefficient of the active reference transaction from the trained ROM. The measured enable, decoded address, and signed word give the exact reference row. Other clocks report no rotary read. [Cached rotary fetch records](source-cached-step-rotary-read-rows.lisp)

ACL2 also proves exact read rows for explicit weights, token-indexed embeddings, and exponential lookups. It links the age-one ROM requests to the operands captured on the preceding clock. Together with the tape, scalar, scratch and K/V results, this proves that the observer's entire list of enabled read ports, addresses, and values matches the reference in physical port order. [Complete cached read records](source-cached-step-read-records.lisp)

On the second fetch clock, the observer satisfies V2. The clock emits exactly one indexed ROM read for embedding and exponential lookup instructions, and emits no effects for other instructions. [Cached second fetch record](source-cached-step-second-fetch-record.lisp)

On the first fetch clock, the observer also satisfies V2. ACL2 checks the operand order at all 104 instruction sites with symbolic operands and coordinates. If a reference instruction uses the same operand more than once, the first physical read supplies that operand and V2 accepts the single recorded read. [Cached first fetch record](source-cached-step-first-fetch-record.lisp)

After the two fetch clocks of a released, uncancelled cached instruction, the observer retains the reference rows. ACL2 proves that those rows supply every issue operand address in reference order and that the measured destination port decodes to the reference destination. [Cached issue addresses](source-cached-step-issue-addresses.lisp)

On every reached cached issue clock, ACL2 proves that the observer emits one
issue event with the reference operation and ordered operand addresses. The
destination also agrees with the reference, TX stays idle, and the observer
reports no memory accesses or commit. Both iterative units are idle through the two
preceding fetch clocks. On issue, the sampled busy transition identifies the
selected divider or square-root unit, and the measured multiplier controls
identify the general or trained-coefficient lane.
[Issue clock history](source-cached-step-issue-history.lisp) ·
[Issue observation](source-cached-step-issue-observation.lisp)

ACL2 matches every sampled operand value, including the tape token, attention
cache words and the embedding and exponential responses. The complete issue
record satisfies V2. From an accepted STEP with its verified launch state,
every finite segment of released, uncancelled clocks satisfies V2, including
a segment that ends at token commit.
[Operand sampling](source-cached-step-operand-sampling.lisp) ·
[Issue record](source-cached-step-issue-record.lisp) ·
[Running trace](source-cached-step-running-trace.lisp)

### From received bytes to transmitted replies

Whenever the RTL decodes CLEAR on a released clock, all 571 monitored enables are low, even if a STEP was in progress and the previous state contained unknown values. The divider and square-root unit both become idle. The observer emits exactly one invalidation for that edge and drops the previous owner. Two ACL2-checked LRAT certificates cover the pre-edge enables and the post-edge engine states. [CLEAR cancellation theorem](source-clear-cancellation.lisp)

When the receiver, parser and transmitter agree with the reference and the sampled service controls are in range, a CLEAR accepted by the reference reaches that physical cancellation circuit. The service starts the `0x82` reply, zeros the tape length and cached length, and clears the controller registers. From that edge onward the full V2 relation holds through any command traffic before the next accepted STEP. This recovery theorem permits arbitrary prior model memory and arithmetic state. When a valid CLEAR interrupts the first STEP, ACL2 derives these conditions from the external pin history. In the observed trace from reset, the interrupting edge and every following edge before the next accepted STEP match the reference under V2, including the acknowledgment and any intervening command traffic. [First-STEP interruption and recovery](source-first-step-clear-recovery.lisp) · [Return to the command protocol](source-clear-recovery.lisp)

The [parser history](source-command-history.lisp) compares the actual CLEAR signal, receiver state and partial packet after each edge with the published receiver and packet parser. It starts with arbitrary power-up state, allows reset to interrupt a frame, and on released clocks requires the sampled sending, busy, completion and length fields to be binary and within their declared widths. The [service-mode proof](source-service-modes.lisp) connects the measured next busy, sending, length and cached registers and ten command, work and tape signals to the mode invariant. Under the invariant and its input widths, CLEAR cancels work, transmitting suppresses commands and core work, and completion advances length and sets the cached prefix.

The [command history](source-command-dispatch.lisp) checks the actual APPEND, START, CLEAR and RESPOND wires against packets assembled by the independent receiver and parser. On each triggered reply it also compares the response kind and token. This includes malformed packets, commands during transmission and resets during reception. On released edges the theorem assumes the measured service controls and length have their declared widths. It requires a nine-bit winner only when the core signals completion. The running invariant supplies those conditions and links the measured service inputs to the reference throughout each STEP.

For **every** binary pin history, the [transmitter history](source-transmit-history.lisp) proves that the TX pad follows the serializer driven by the reply pulse, kind and token sampled on that same run. When those fields are in range on released clocks and reply requests occur only between frames, the TX bits equal the reference frame encoding and timing, including a reset midway through a reply. The top-level theorem establishes the matching TX sequence for arbitrary binary traffic. [Reference UART theorem](source-reference-transmitter.lisp)

At the first accepted STEP, the source receiver, partial input packet and transmitter agree with the reference. ACL2 carries that agreement through any uninterrupted running prefix, including a completion. On intervening clocks the UART stays idle, even with unknown values on the unused reply-data inputs. On completion it starts the reference 0x81 frame. The serial proof uses the core’s busy, length, DONE and winner signals. The first-STEP arithmetic, winner and UART theorems now supply those signals on every released, uncancelled first-STEP prefix through completion. [First-STEP external-input theorem](source-first-step-clear-trace.lisp) · [Running serial theorem](source-running-serial.lisp)

The [record theorem](source-record-pins.lisp) proves that every V2 record contains the TX pad sampled on its own edge and that the trace has exactly one record per edge. Using the published reference service’s numerical proof, ACL2 reduces the full source claim to two equalities on the same history. It requires agreement of the physical TX sequence with the reference and agreement of the ordered observed effects under the V2 read rule. The reference already proves freshness for every reference commit. The cached commit and top-level theorems connect the physical tape writes and observed commits to that reference contract. [V2 refinement theorem](source-v2-refinement.lisp)

### Before the first clock

The unconditional configured-power-up TX claim has a source counterexample.
In `boundary.sv`, the service reset starts low by declaration. In
`fixed_uart_tx.sv`, `busy_q` and `shift_q` have no declaration initializer.
With the clock initially low and reset already low, neither event in
`@(posedge clk or negedge rst_n)` has occurred. The elaborated output is
`X` with the four-state initial values. If an arbitrary binary prior state
is admitted, `busy_q=1` and `shift_q[0]=0` give TX low. Both the
elaborated equations and Icarus give TX high after the first rising edge
under reset. The published fitted theorem has its own configured primitive
initialization and asynchronous-reset semantics.

## Replay

The public checkout contains all 247 source RTL books and the 164 shared
fit14 prerequisite book instances. Start at the repository root on a Unix-like
host with Python 3, Git, ACL2 8.7 built on SBCL, and CaDiCaL 3.0.0
on `PATH`. The proof host used SBCL 2.6.10. Obtain `IDE/simlib/gw5a/prim_sim.v`
from Gowin Standard EDA 1.9.12.04. Its SHA-256 is
`7109c2568188627465d218bc099cf72f12e90807c21d4d862d2335b499043544`.
Both proofs use the same vendor file and corrected VL/SV front end.
[Toolchain and patch](../stories260k-fit14/replay/README.md#rebuild-the-certificates) ·
[Vendor download and component notices](../stories260k-fit14/replay/README.md#prepare-the-hardware-inputs)

You can read the theorem statements and their assumptions directly on GitHub.
To check the release files locally without installing ACL2 or the vendor library,
run `python3 -I -S -B tools/verify_release.py --strict` from a clean checkout
using Python 3.12.

From the repository root, set the installation paths and prepare the exact
[netlist evidence snapshot](https://github.com/Berkeley-AI-Risk/inference-only/tree/0fa777596b4a7e229dbf151c942508427eebb77b/evidence/stories260k-fit14)
pinned by the source replay. It checks all 1,044 files, including the
netlist guide, which has since changed. Keep the RTL proof in the current
checkout. In a shallow clone, fetch the pinned commit first with
`git fetch --depth=1 origin 0fa777596b4a7e229dbf151c942508427eebb77b`.
Use the same shell for the remaining steps.

```sh
export ACL2=/absolute/path/to/saved_acl2
export ACL2_SYSTEM_BOOKS=/absolute/path/to/acl2-8.7/books
export GOWIN_PRIMITIVES=/absolute/path/to/IDE/simlib/gw5a/prim_sim.v
export SBCL_USER_ARGS='--control-stack-size 2048 --dynamic-space-size 16384'
FIT14_REV=0fa777596b4a7e229dbf151c942508427eebb77b
FIT14=$(mktemp -d /tmp/stories260k-netlist.XXXXXXXX)
git archive "${FIT14_REV}:evidence/stories260k-fit14" | tar -x -C "$FIT14"
RTL="$PWD/evidence/stories260k-fit14-rtl"
```

For a fresh installation, apply the patch once to the matching 8.7 books
and certify the system prerequisites. With an already corrected and certified
installation, proceed to project reconstruction. The runner verifies all
1,154 system source digests in either case.

```sh
patch -d "$ACL2_SYSTEM_BOOKS" -p1 < "$FIT14/replay/acl2-8.7-vl-nonblocking.patch"
python3 -I -B "$FIT14/replay/prepare-system.py" --books "$ACL2_SYSTEM_BOOKS" \
  --certify-with "$ACL2" --jobs 1
```

### Reconstruct the exact source project

Choose a new, space-free scratch directory. The preparation script uses the
12 staged RTL files and headers in the sibling netlist package, six ROM image
files reconstructed from its published integer tensors, four project and
constraint files, and three PLL files derived from the pinned Sipeed example.
It matches all 25 digests before writing the project. The optional checkpoint
check independently reproduces the published tensor book from the original
model. [Qualified input manifest](project/inputs.json) · [Staged RTL sources](../stories260k-fit14/replay/ancestor-rtl/) ·
[Checkpoint and ROM verification](../stories260k-fit14/replay/README.md#check-the-generated-rom-and-startup-tables) ·
[License and provenance](../stories260k-fit14/replay/NOTICES.md) ·
[Board constraint notices](../../THIRD-PARTY-NOTICES.md#tang-mega-board-constraints)

```sh
WORK=$(mktemp -d /tmp/stories260k-rtl.XXXXXXXX)
git clone --filter=blob:none --no-checkout https://github.com/sipeed/TangMega-138K-example.git "$WORK/board-examples"
git -C "$WORK/board-examples" sparse-checkout set ddr_memory/ddr_memory_test_uart/src
git -C "$WORK/board-examples" checkout --detach 06e7d8b118d345915ab6f257b7c22226f81575cd
python3 -I -B "$RTL/prepare-project.py" --board-examples "$WORK/board-examples" \
  --output "$WORK/project"
```

### Certify and read back the theorem

For a quick input check, append `--prepare-only` to the following command
and use `"$WORK/preflight"` for its work directory. That checks the project,
the full 1,044-file public evidence snapshot, the corrected system sources
and the 17 prepared HDL inputs. For certification, run the command as shown
with a new work directory. It certifies 164 shared prerequisites and 247 RTL
books serially. Allow roughly nine hours of proof work on the original host,
plus process startup and system-book preparation. This estimate comes from
the individual book certification logs.

```sh
python3 -I -B "$RTL/replay.py" --acl2 "$ACL2" --evidence "$FIT14" \
  --project "$WORK/project" --primitives "$GOWIN_PRIMITIVES" --work "$WORK/replay"
```

A successful run ends with `Fresh source-RTL readback passed`. Inspect
`$WORK/replay/readback.log` for `:STORIES260K-RTL-READBACK-OK`. A new ACL2
process checks 459 theorem names, the exact formulas, rule classes and
world metadata of the three inference-only exports and the write-port
coverage theorem, and the approved trust tags. The runner compares the hashes
of all loaded project sources and the normalized system load paths in
`readback.paths`. [Readback specification](readback.lsp) ·
[Verification runs and certificate reuse](REPLAY-RECEIPT.md)

### Inspect the UART before the first clock

With Icarus Verilog 13.0, the same staged project gives an independent
simulation of the source UART at startup. The expected TX values are
`x` before the rise and `1` after the first rising edge under reset.

```sh
(
  cd "$WORK/project" || exit 1
  iverilog -g2012 -DSYNTHESIS -I . -s source_startup_test -o "$WORK/startup.vvp" \
    "$RTL/startup-test.sv" boundary.sv service.sv core.sv cluster-mul.sv \
    fixed_uart_rx.sv fixed_uart_tx.sv board0_exact_isqrt_u45_iterative.sv \
    board0_exact_rne_div_signed64_iterative.sv board1_fixed_attention_exp_lut_sync.sv \
    "$GOWIN_PRIMITIVES" && vvp "$WORK/startup.vvp"
)
```
