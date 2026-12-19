# An inference-only theorem for the temperature-one stories260K RTL

This directory contains the ACL2 source theorem for the exact staged fit03
SystemVerilog. Fit03 adds temperature-one sampling and a 128-bit SETTINGS
command to the stories260K UART inference service.

[Fit03 design, netlist theorem and reference](https://github.com/Berkeley-AI-Risk/inference-only/tree/cb08cb55394558a2b681625bd2a4c84483179346/evidence/stories260k-fit03) ·
[Greedy source proof](https://github.com/Berkeley-AI-Risk/inference-only/tree/cb08cb55394558a2b681625bd2a4c84483179346/evidence/stories260k-fit14-rtl)

## The source RTL theorem

[ACL2’s top-level theorem](source-sampled-inference-only.lisp) quantifies over
every finite, nonempty history of binary reset and RX samples whose first
rising edge samples asserted reset. The reset input is the qualified
active-low service reset. The digital model holds each input pair through
both half-cycle evaluations and treats global set/reset as released. The
theorem allows arbitrary saved RTL state before that reset edge.

On each rising edge, the theorem compares the UART TX level and the ordered
work effects derived from the elaborated source ports and saved state with
the fit03 sampled service specification. Identical operand reads in a single
read batch may share a physical fetch. At a token commit, the specification
recomputes the fixed-point scores from the full pre-commit tape and uses the
seed and generator state carried by the same history. The selected token and
successor generator state must both match that fresh recomputation.

The command and sampling proofs cover the SETTINGS checksum and deadline,
zero-seed normalization, CLEAR rewind, reset, and incomplete or cancelled
requests. When an accepted STEP finishes, the proof links the token write,
generator advance, and UART reply to the same physical transaction.
The finite-history induction handles any number of subsequent requests and any
finite prefix that ends while a request is still running.

The [fit03 fitted-netlist proof](https://github.com/Berkeley-AI-Risk/inference-only/tree/cb08cb55394558a2b681625bd2a4c84483179346/evidence/stories260k-fit03)
starts at configured power-up. Its top-level theorem compares the serial
transmit trace on every clock. The ordered work comparison above belongs
to the source RTL theorem.

## Source model

[fit03-source.lisp](fit03-source.lisp) elaborates the complete source board,
resolves the actual service and sampler instances, and compiles that sampler.
It checks that the board, boundary, and both UART modules are identical to
the elaborated fit14 counterparts. It also checks that the UART, score,
seed, and sampler completion signals connect through the fit03 service.
[source-service-machine.lisp](source-service-machine.lisp) compiles the
whole service hierarchy and records both sides of every sampled rising edge.
[source-core-comparison.lisp](source-core-comparison.lisp) derives the
core-driver differences between the two elaborations. The differing drivers
are the four cursor or busy registers and the variant-specific output ports.
The instance names and alias pairs agree. The
[hierarchy check](source-core-hierarchy.lisp) compares the 492 distinct
elaborated modules below the core with their fit14 counterparts. The
[normalized core comparison](source-core-normalization.lisp) confirms
identical delays and identical drivers after removing the four control
drivers and the variant-specific output ports.
[The composed core check](source-core-cut-reclose.lisp) confirms that the two
standalone core elaborations give identical equations with these four drivers open. Replacing
those open inputs with each design's own drivers reconstructs all 2,108
common combinational expressions and 1,759 delay expressions in that design.
[The core evaluation theorem](source-core-cut-semantics.lisp) derives equal
evaluations of those equations when the shared datapath's inputs agree in
the two environments. The [instance check](source-core-instance.lisp) ties
all 699 observed core signals in the whole fit03 service to the standalone
core equations with the instance's actual connections. For the operand
expression that depends on the packed weight image, ACL2 substitutes shared
subexpressions back into the two compared terms and checks exact reconstruction
before comparing the reduced four-state expressions.
The [service overlay](source-core-raw-overlay.lisp) also compares the standalone
core's 2,115 normalized combinational equations and 1,759 normalized delay
equations under the actual service aliases. Composing the delay drivers with
the service connections recovers the corresponding compiled state updates.
Evaluating those bound drivers gives the complete projected next core
state on the configured service edge.
The [paired state update](source-shared-core-state-step.lisp) compares
both compiled service edges when the resolved inputs to their corresponding
core delay drivers agree. The circuit comparison leaves the reached-state
invariant relating these inputs as a separate obligation.
The [physical pre-head step theorem](source-core-physical-prefix.lisp)
applies the same checked width crops to both standalone results. The
[physical input theorem](source-core-physical-inputs.lisp) derives equal
projected next states below PC 99 when the current core projections, eight
bound live ports, and common configuration words agree. The fixed core
memory operands depend only on the common configuration words. The [arithmetic history](source-sampled-finish-arithmetic-request.lisp) derives
port and state agreement along reached runs.
[The reference comparison](reference-core-correspondence.lisp) gives the
common part of the sampled and greedy instruction plans and relates their
core states and work events while the plans share an instruction. The event
comparison omits the sampled score and maximum records.
Using it on a physical run requires showing that the two cores read
matching tape words and enter that instruction in matching states.
For a valid cached length below the tape length, the [reference duration
theorem](reference-sample-deadline.lisp) matches the sampled instruction
plan and sampler clock count to the fitted reference countdown formula.
[source-core-control.lisp](source-core-control.lisp) checks the four changed
registers at a shared controller cut. They follow the greedy equations
before the final score retirement, where fit03 stops and fit14 continues.
The [head schedule proof](source-head-schedule.lisp) reads the normalized
fit03 core drivers and checks the clear and tied multiply-accumulate loops.
At the controller cut, it checks the cursor update and the score-write strobe
at the last column of each logit row. The cut sets the core to busy with reset
released, cancellation and fault low, and both fault checks low.
The [cursor projection](source-head-service-clock.lisp) follows the measured
pre-edge inputs through those compiled cursor equations to the six observed
post-edge cursor fields.
The [saved cursor theorem](source-head-state-carry.lisp) identifies the
observed cursor before and after the clock with the two saved states.
The [decode](source-head-service-decode.lisp), [retirement](source-head-service-controls.lisp),
and [score write](source-score-clock.lisp) books give the physical
contacts for the two head instructions under the stated live input and
width conditions. The [order theorem](source-head-order.lisp) proves that
each valid prefix of the extracted head clock emits consecutive score
indices. The [head handoff](source-sampled-arithmetic-to-head.lisp) establishes the entry
state for the [reached head proof](source-sampled-finish-head-request.lisp).
The [fault check](source-head-no-fault.lisp) shows that the measured COPY
and MAC operations cannot assert either core fault contact. The
[active edge theorem](source-head-active-edge.lisp) gives the scheduled
next saved cursor when the measured contacts satisfy the head control cut.
It permits X and Z in the inactive position, layer and start contacts.
The [released cursor theorem](source-head-contact-widths.lisp) discharges
the feedback and inactive loop-input width conditions from the measured RTL.
With reset released, cancellation and saved fault low, and a busy core
at PC 98 or 99 with a width-valid saved head cursor, it gives the
scheduled next cursor on one source edge. The [saved fault theorem](source-head-fault-carry.lisp)
shows that a zero saved fault remains zero on a released, uncancelled
edge when both measured fault checks are low.
From the busy PC-98 entry cursor with zero row, column, age and depth and
a zero saved fault, the [measured head history](source-head-score-order.lisp)
proves that 266,240 released, uncancelled source edges emit all 512 score
indices in order and leave the core idle with its fault still zero. Establishing
that a request reaches this entry and that the written words are the trained
reference scores are separate obligations.
The [shared score history](source-head-sampler-order.lisp) proves that the
sampler observes those same 512 ordered write indices on the very same
configured pin history.
The [arithmetic pipeline](source-head-mac-arithmetic.lisp) checks measured
trained MAC operand capture, product registration, accumulation, and
result selection at their respective control cuts. At PC 99, the
[logit operand theorem](source-logit-operands.lisp) gives the exact signed
extensions of the saved 40-bit partial dot product, 10-bit coefficient,
and 16-bit activation on the measured MAC input buses.
The [standalone transition proof](source-core-standalone-prefix.lisp)
establishes equality of all 1,759 next-state words on the same
four-state environment for each defined PC from 0 to 98. The
[core input agreement theorem](source-core-entry-agreement.lisp)
extends the comparison to different environments that agree on the
1,759 saved words, eight live input ports, and 196 memory configuration
inputs. The [closed service binding](source-core-closed-instance.lisp)
also connects the 1,759 standalone saved-word equations to the
elaborated service transitions of each RTL version. Its checker
compares shared operators by congruence and uses size-limited four-state
checks for differences. Establishing input agreement along reached
service histories is a separate obligation.
The [core launch proof](source-core-launch-positions.lisp) gives the
saved running cursor from an idle accepted measured launch. It sets the
initial position to the cached count and the last-position bound to the
tape length minus one. The [STEP checksum theorem](source-step-launch.lisp)
derives the launch from the measured idle frame, including the physical
wiring of start, reset and cancel and the absence of arithmetic issue
and result faults on an idle edge.
The [head memory-control theorem](source-head-memory-controls.lisp)
gives the measured read and write enables and addresses for the logit
and activation banks at PC 98 and PC 99, with defined live and store
contacts and width-valid coordinates. The [scratch array theorem](source-scratch-memory.lisp)
binds all fourteen actual scratch arrays to the proved array transition.
With defined enables and active addresses, it gives the addressed
old-word read and preserves unwritten rows. The
[MAC register theorem](source-head-mac-registers.lisp) reads the operands
and intermediates from saved state before and after each edge. The
[tied weight address theorem](source-head-weight-address.lisp) identifies
the measured embedding ROM address with 64 times the vocabulary row
plus the activation column at PC 99. The [configured weight port](source-fit03-weight-port.lisp)
reads the corresponding authenticated 10-bit trained coefficient at
every legal enabled address. The [MAC clock controls](source-head-mac-controls.lisp)
select the trained lane and issue on the third clock of a released PC 99 slot.
The [saved MAC transitions](source-head-mac-slot.lisp) give the operand
capture, product registration and addition at the measured pipeline clocks.
The [intervening clock theorem](source-head-mac-retirement.lisp)
holds the saved accumulation result on ages 5 and 6 of a released
tied-logit slot when its saved words have the declared widths.
The [signed reference word theorem](source-head-mac-reference-word.lisp)
identifies the low 40 bits with the reference multiplication and
addition and proves exact signed decoding for an in-range sum.
The [six-clock MAC window](source-head-mac-carry-window.lisp) joins the
measured issue, accumulation, hold, and retirement for a released
PC 99 slot under its saved data-width conditions. The
[dot product bound](source-head-dot-range.lisp) proves that a pure fold of
at most 64 signed 10-by-16-bit terms accumulated from zero decodes to the
exact reference sum. The [head memory clock](source-head-scratch-clock.lisp)
joins the decoded controls to the physical logit and normalization
arrays. The [operand fetch theorem](source-head-fetch-slot.lisp)
relates the first released PC 99 clock to the actual registered
logit, trained coefficient, and normalization word.
The [two-clock fetch proof](source-head-slot-operands.lisp) carries these
three numeric words through the wait clock to issue. The [MAC width
proof](source-head-mac-widths.lisp) checks both logic components of the
accumulator and product against their 64-bit declarations. The [clear
operand proof](source-head-clear-operand.lisp) checks that the physical
PC 98 instruction selects immediate zero. The [reference row
theorem](source-reference-logit-row.lisp) connects the 64 encoded
trained terms to the reference logit at each vocabulary row. The [reached head proof](source-sampled-finish-head-request.lisp) composes the
physical row writes from the reached normalization state.
A [packet control theorem](source-head-score-controls.lisp) proves that a
measured busy core inhibits the sampler seed write. The
[score-capture history](source-head-capture-run.lisp) derives the
physical capture controls across a released, uncancelled head prefix
within its schedule budget and from a valid cursor with quiet saved
fault. The [three-edge arithmetic proof](source-head-mac-window.lisp)
computes the tied MAC word from defined saved operands on consecutive
released age-2, age-3 and age-4 clocks. On the final column's
[retirement edge](source-head-score-data.lisp), the score contact
carries the low 40 bits of the measured saved MAC word.

[source-startup.lisp](source-startup.lisp) checks the parsed boundary
declarations and the sampler's `$readmemh` statement. Under the same digital
clock and sampling assumptions as fit14, the first two rising edges sample
reset. The exact UART output can be unknown before the first clock and
becomes idle on the rising edge under reset.
[sampler-image.lisp](sampler-image.lisp) reads the 4,096 sampling ROM values
and checks that they are the prefix of the fixed-point reference table.

[source-packet.lisp](source-packet.lisp) and
[source-packet-registers.lisp](source-packet-registers.lisp) check command
acceptance, timeout, CRC, and state updates under binary, width-correct
inputs at the parser-state cut. The [SETTINGS payload proof](source-settings-payload.lisp)
shows that the sixteen data-byte captures form a fully defined little-endian
seed even when the previous payload register contains X or Z bits.
The [parser contact theorem](source-parser-contact-step.lisp) binds all nine
parser fields to the measured pre- and post-edge signals. The [parser reference
theorems](source-parser-reference.lisp) relate the parser cut to the reference's
partial packet, CRC, timeout, and frame boundary on released steps where
the transmitter is idle and the sampler is completing no request. The [saved-field
theorems](source-parser-saved-fields.lisp) allow X and Z in the pending seed
when checking length and cached length, and in both the pending seed and
inactive winner when checking the six parser prefix fields.
[source-configuration.lisp](source-configuration.lisp)
checks the 205 free inputs. Only clock, qualified reset and RX can vary
as pins. The other inputs have configuration keys disjoint from the pins
and state. [source-common-images.lisp](source-common-images.lisp) reads the four
fit03 initialization files and compares their integer values with the trained
reference tensors. [source-fixed-model.lisp](source-fixed-model.lisp) checks
the source initializers and memory modes and uses the verified fit14 packing
for the common memories. It adds the sampler table from the authenticated
4,096-entry image. [The fixed-value checks](source-fixed-values.lisp) verify
the exact inherited key set before extraction and all 202 concrete values
in the resulting fit03 configuration.

[sampler-generator.lisp](sampler-generator.lisp) checks extracted low and
rising phase equations for authorized seed loads, CLEAR rewind, reset, and
the terminal sampler's generator update. [sampler-step-link.lisp](sampler-step-link.lisp)
connects the selected generator equations to the compiled sampler's next
state. The [arithmetic](sampler-arithmetic.lisp) and [scan](sampler-scan.lisp)
books check the XOR-based generator's draw, the product step, score
maximum, mass accumulation and CDF crossing on width-correct inputs.
[sampler-timing.lisp](sampler-timing.lisp) checks the 3,138-clock countdown
and every prefix of the isolated sampler after the last score store, with
reset released, CLEAR low and no further score writes.
[sampler-lookup.lisp](sampler-lookup.lisp) connects the packed sampling ROM
to the authenticated table and checks the live lookup and cutoff equation.
[sampler-rows.lisp](sampler-rows.lisp) checks the physical read index and the
forty-bit slice updated by both the score store and mass store. Its
[row frame lemma](sampler-row-frame.lisp) establishes that replacing one
aligned word preserves every other word. The [four-state extension](sampler-row-four-state.lisp)
covers X and Z in the old memory and write data. The [score-load proof](sampler-score-load.lisp)
shows that filling all 512 rows in order replaces all prior integer row bits.
The [maximum proof](sampler-score-maximum.lisp) checks that the first score
defines the maximum despite prior unknown bits and that folding the signed
maximum agrees with the reference. The [mass value proof](sampler-mass-value.lisp)
shows that the two extracted gap and lookup steps compute the reference
mass on signed scores bounded above by the stored maximum. The [CDF proof](sampler-cdf-loop.lisp)
uses the extracted crossing equations to select the first interval from an
ordered series of 512 reference masses supplied at the row-data inputs.
The [mass scan](sampler-mass-loop.lisp), [draw](sampler-draw-reference.lisp),
and [64-clock product](sampler-target-loop.lisp) connect the extracted
numerical operations to the corresponding reference stages. The
[combined numerical result](sampler-reference-result.lisp) proves that
putting those stages together on 512 ordered 40-bit score words, a stored
maximum equal to their signed maximum, and two defined 64-bit PRNG words
yields the reference sampler's token. The
[row-store theorem](sampler-row-stores.lisp) interprets the compiled slice
update and proves the value of each row after the update. The [physical
score-load proof](sampler-physical-score-load.lisp) applies this frame result
to the compiled score-write equations. Loading all 512 ordered scores
establishes their values even when the old memory contains X or Z. The
[physical row read](sampler-physical-row-read.lisp) and [mass
store](sampler-physical-mass-store.lisp) interpret the compiled memory
accesses. An [extracted mass step](sampler-physical-mass-step.lisp) reads
the addressed score, replaces it with the reference mass, preserves all
other rows, and updates the total, row, and phase. It assumes defined 40-bit
score and maximum words ordered by signed comparison, a packed four-state
memory of the declared width, and an unsigned total below 2³⁹.
The [entry timing checks](sampler-live-timing.lisp) keep the old bit index
unconstrained until the product phase initializes it. The
[phase frame theorem](sampler-phase-frames.lisp) compares the specialized
equations for each phase against the fields it leaves unwritten when reset
is released and CLEAR, seed write, and score write are all low.

The [sampler projection](source-sampler-observer.lisp) compares the whole
service's pre-edge completion, busy, and winner signals and the post-edge
seed and PRNG registers with equations extracted from the sampler. The
[sampler state theorem](source-sampler-state.lisp) connects the next values
of all 18 stored sampler fields in the elaborated whole service, including
the packed row memory, to the equations of the sampler instance. The
[sampler clock theorem](source-sampler-clock.lisp) expresses that update in
terms of the saved sampler state, the measured input contacts, and the ROM.
The [live phase theorem](source-sampler-live-clock.lisp) connects the written
and retained register projections to the corresponding extracted equations.
The [row clock theorem](source-sampler-row-clock.lisp) proves that on a live
READ_SCORE or READ_MASS clock the actual selected row becomes the saved
row data and the phase advances. This edge uses released reset, low CLEAR
and seed and score write enables, and a defined nine-bit row index.
The [register frame theorem](source-sampler-register-frame.lisp) shows
that a live edge carries every unwritten field unchanged from a
width-correct four-state saved state. The
[reconstruction](source-sampler-reconstruct.lisp) combines that frame with
the written values to give the full next register vector. The
[gap and lookup](source-sampler-gap-clock.lisp),
[mass sum](source-sampler-sum-clock.lisp), and
[random draw](source-sampler-draw-clock.lisp) books check the local
sampler's individual live transitions using the typed registers required
by each phase. The [CDF theorem](source-sampler-cross-clock.lisp) checks
the observed prefix, row, selection and phase updates, along with DONE
and the winner on a live crossing, from the measured sampler state.
The [four-clock mass theorem](source-sampler-mass-clock.lisp) composes a
read, gap, lookup, and sum for one sampler row using the authenticated ROM. With a
defined score and an upper-bounding signed maximum, it writes the reference
mass into the selected row, advances the phase and index, and adds that
mass to the bounded running total. The [product clock](source-sampler-product-clock.lisp)
and [accumulator projection](source-sampler-product-run.lisp) relate a
local multiply clock to the numerical recurrence and establish that the
last multiply clock also initializes the CDF row, prefix, and selected
registers. The prefix and selected registers may contain X or Z before
that initialization.
The [measured mass window](source-sampler-mass-window.lisp) lifts the
four-clock result to the configured service with the required measured
live and write-inactive contacts. The
[CDF clock pair](source-sampler-cdf-pair.lisp) composes the local READ_MASS
and CROSS edges. It reads the addressed physical mass, updates the
prefix and selection, and preserves the mass rows and target. The
[score capture clock](source-sampler-score-clock.lisp) writes the supplied
index and score to the packed row bank on an isolated idle sampler edge with
score write enabled, reset released, and CLEAR and seed write inactive.
The first score defines the maximum even with old X or Z bits, and the
last score starts the mass pass. The [ordered local score pass](source-sampler-score-pass.lisp)
establishes these effects for all 512 supplied writes. It proves their
exact row contents and the signed maximum fold. The [sampling entry theorem](source-sampler-score-entry.lisp)
shows that this complete write sequence satisfies the numerical sampler's
entry condition when the resulting generator words are defined.
The [score input history](source-sampler-score-inputs.lisp) proves that
idle clocks between writes preserve the sampler words with CLEAR and
both write enables low. On the accepted write clocks the inactive seed
bus can contain X or Z. The [measured score entry](source-head-sampler-entry.lisp)
establishes the sampler entry from an idle sampler and an observed,
released score history with the 512 consecutive indices and defined
scores, the specified low controls, and defined resulting generator
words. The history ends with the last score write. The [reached head and sampler proof](source-sampled-head-sampler-complete.lisp)
supplies this history and its trained values.
Two [isolated live draw clocks](source-sampler-draw-pair.lisp)
from a typed phase-5 saved state produce the reference random word from the
two defined generator words and initialize the product registers while
preserving the mass bank.

The [complete local mass pass](source-sampler-mass-run.lisp) writes each
reference mass to its physical row and computes their total. The
[64-clock product pass](source-sampler-product-loop.lisp) computes the
reference target and initializes the CDF registers. The [complete local CDF
pass](source-sampler-cdf-run.lisp) selects the interval with an inclusive
lower and strict upper bound from the 512 physical masses. The
[combined local result](source-sampler-numerical-execution.lisp)
proves that this sequence returns the `ts-sample` token from a typed
phase-1 state with row and total zero, all 512 supplied score words already
stored, their correct signed maximum, and the two defined generator words.
The [measured sampler run](source-sampler-finished-history.lisp) gives the
same saved selection after 3,138 service edges under its measured release,
active-phase, and write-disabled conditions. At a typed terminal crossing,
the [winner projection](source-sampler-terminal-selection.lisp) identifies
the measured winner with the next saved selection. The
[measured commit theorem](source-sampler-result-commit.lisp) combines this
with the 3,138-edge result. Given its prepared entry, active history,
terminal crossing and tape-contact conditions, the physical tape stores
the reference token at the measured length and preserves every other row
on that final edge.
The [busy gate theorem](source-sampler-quiet-controls.lisp)
checks that measured sampler busy disables APPEND, STEP launch and SETTINGS seed write.
For a reached request, the proof must establish the prepared entry
and derive the release and CLEAR conditions from the matched protocol.
The [sampler history theorem](source-sampler-trace.lisp) shows that clocking
the isolated sampler with the seven measured inputs on every edge reproduces
the history of all 18 stored sampler fields in the whole configured source.
Every clock uses the same authenticated ROM as a fixed input. The
[width checks](source-sampler-widths.lisp) bound both four-state components
of each saved field by its declared width.
The [active history theorem](source-sampler-live-history.lisp) gives the
same stored-state history from an isolated clock when the measured
reset, CLEAR, and write contacts maintain the live phases with writes disabled.
The [timing projection](source-sampler-timing-clock.lisp) matches one
isolated active clock's actual saved phase, row and bit index to the
countdown model. The old product index may contain X or Z outside the
product phase. The [isolated countdown proof](source-sampler-timing-run.lisp)
follows every active prefix and reaches phase 9, row 511 after 3,137
clocks from phase 1, row 0. The next clock leaves the sampler idle.
The [busy projection](source-sampler-active-controls.lisp) identifies the
measured busy flag from a defined saved phase. The
[parked core theorem](source-core-parked-during-sampling.lisp) shows
that when sampler busy is high and the core is idle, the next saved
core busy bit stays low and the measured score and seed write enables
are low. The [configured active-run theorem](source-sampler-active-run.lisp)
derives the active trace conditions for all 3,138 clocks when the
sampler starts with a prepared bank, the core is parked, reset stays
released, and CLEAR stays low. It establishes the reference saved
selection under those conditions. The [numerical terminal proof](source-sampler-terminal-operands.lisp)
establishes the defined row, selection, mass, prefix and target at clock
3,137 in the isolated numerical run from the prepared bank.
The [physical terminal proof](source-sampler-physical-terminal.lisp)
derives the measured CDF inputs on the last edge of the configured
released, uncleared run with a prepared bank and parked core.
The [prepared-run commit theorem](source-sampler-prepared-commit.lisp)
then gives the measured winner and DONE and, under its tape-contact
width and enable conditions, the physical tape write and preservation
of every other row. The [physical generator theorem](source-sampler-physical-generator.lisp)
preserves both saved generator pairs throughout a released, uncleared
prefix shorter than 3,138 clocks. On clock 3,138 it preserves the
configured pair and advances the running pair once by the reference rule.
The theorem starts from a prepared bank, a parked core, and defined
initial generator words.

The [head-to-sampler theorem](source-head-and-sampler-run.lisp) combines
the 266,240-clock head and the released, uncleared 3,138-clock
sampler segment for the configured source.
It starts from a released head entry with a quiet saved fault and an
idle sampler. Given defined observed score words, a defined running
generator at the end of the head, and the tape-contact conditions, it gives DONE,
the reference sample of the observed scores, and the physical tape write. The
[head-to-sampler generator theorem](source-head-sampler-generator.lisp)
gives the reference generator successor for those same scores and the
defined saved generator pairs at the end of the head.
The [head generator frame](source-head-generator-frame.lisp) proves that
the complete released head preserves both generator pairs from entry to
exit when those words and the captured scores are defined and the sampler
starts idle.

The [reference cache proof](reference-sampled-cache.lisp) shows that
omitting the two greedy reduction blocks preserves every score. Resuming
from reference memory that agrees with the cached prefix outside the
head's write locations produces exactly the fresh sample on the
extended tape and preserves that memory agreement for the next extension.
The [head cache proof](source-sampled-head-reusable-cache.lisp) joins the
physical cache on reached STEP requests to that reference agreement.

The [receiver projection](source-receiver-projection.lisp) checks the update of
all eight physical receiver fields. The [receiver state proof](source-receiver-state.lisp)
checks their reset values and shows how those fields pass through a released
low phase and into the next source state. Its [step theorem](source-receiver-step.lisp)
connects the measured fields to the exact fixed UART receiver equations
shared with fit14. The [receiver history theorem](source-receiver-history.lisp)
proves that the decoded RX state agrees with the reference on the first
reset edge with either binary RX value, and on every finite binary reset
and RX history thereafter. The
[packet projection](source-packet-projection.lisp)
checks that the source observes the cut equations for command outputs and
parser state updates. The [reset contacts](source-reset-contacts.lisp)
prove that an asserted reset suppresses the ten measured command, sampler,
score, core, and tape contacts. The [score contacts](source-score-contacts.lisp)
derive the score-write enable, index, and 40-bit encoding from the actual core
signals. The [tape contacts](source-tape-contacts.lisp) connect the observed
APPEND and sampler completion to the write-enable, address, and data pins
of the tape RAM. In the fixed 9-bit memory mode, the [tape memory proof](source-tape-memory.lisp)
matches the packed RAM and core read-data equations to the shared SDPX9B
instance model. The [configured tape theorem](source-tape-configured.lisp)
connects those equations to the measured post-edge RAM and read-data fields.
The [word step theorem](source-tape-word-step.lisp) derives the addressed
read and write and preservation of every other word. It requires binary
enables and width-correct active addresses and allows four-state tape
contents and write data.
The [transmitter projection](source-transmitter-projection.lisp)
checks the UART registers, wire and ready signals, and response serializer
against the shared primitive. The fit03 CRC driver uses a different expression
and gives the same CRC update on defined bytes and control signals. The
[transmitter clock theorem](source-transmit-clock.lisp) derives the next
saved serializer and UART words from the actual measured response command
on each released source edge. The [shared UART refinement](source-transmit-reference.lisp)
matches the released pre-edge ready and wire values to the saved UART
state. It also matches the clock to the shared serializer on defined
states and commands, including clocks with no new response and unused
payload bits that may contain X or Z. The [response frame](source-transmit-frame.lisp)
checks that a measured sample reply request starts the reference frame
from a defined idle serializer and UART. It gives the wire bit at
every valid frame position and the next position on a released clock
without a new response. The [frame history](source-transmit-frame-history.lisp)
extends that result to every prefix within the remaining five-byte frame
from a canonical saved frame position, when reset stays released and the
measured command requests no new reply.
The [edge projection](source-edge-projection.lisp) connects the pre-edge and
post-edge expressions to the probes on the same configured source execution.
The [expanded observer](source-work-contacts.lisp) resolves 789 physical
contacts, including the core's operands and memory ports. The
[expanded edge model](source-work-edges.lisp) preserves the exact next state
and the observations of the original source execution.
The [contact projection theorem](source-work-contact-projection.lisp)
transfers each shared measured value between the original and expanded
observers on both clock phases.
The [terminal control theorem](source-sample-commit-controls.lisp) checks
the response, cached length, and new length at the binary parser cut on a
terminal crossing, including cancellation by CLEAR. The [PRNG commit
theorem](source-seed-commit.lisp) checks the measured next generator words
on a live terminal edge with defined saved words, even with a pending
payload containing X or Z. The [terminal register theorem](source-terminal-registers.lisp)
gives the corresponding measured length and cache-length updates with a
four-state pending seed when the measured DONE signal agrees with the
terminal decision after accounting for CLEAR.
The [reset initialization theorem](source-seed-initialization.lisp)
establishes the default seed and generator state on an asserted source
reset from arbitrary prior generator values.
The [generator lifecycle theorem](source-seed-lifecycle.lisp) connects the
measured reset, CLEAR, SETTINGS, terminal advance, and ordinary hold cases
to the reference generator update. It allows an unknown seed payload when
the seed write is inactive and an unknown row outside the crossing phase.
The [generator history theorem](source-seed-history.lisp) shows that
repeating this update agrees with the reference on all finite histories
of those defined measured commands starting from defined seed and
generator words.
The [terminal tape theorem](source-sample-tape-clock.lisp) checks that a
measured final CDF crossing writes its selected token at the current
tape length and preserves the other physical words. The
[response control theorem](source-sample-response-clock.lisp) checks that
a measured uncancelled DONE with the core idle, sampler busy, and defined
parser inputs requests a reply of kind 0x81 with the measured winning token.
The [completed head and sampler theorem](source-sampled-head-to-reusable-reply.lisp)
connects this request to the observed reply.

## Replay the source books

Use ACL2 8.7 with the corrected Community Books, SBCL, and CaDiCaL 3.0.0.
The proof books are in this checkout. Stage the pinned evidence in a
separate worktree using a clone that contains the pinned commit.

```sh
git worktree add --detach /tmp/stories260k-fit03-evidence cb08cb55394558a2b681625bd2a4c84483179346
```

Retrieve the pinned GW5A primitive library and Sipeed example following
the [fit14 replay guide](https://github.com/Berkeley-AI-Risk/inference-only/blob/cb08cb55394558a2b681625bd2a4c84483179346/evidence/stories260k-fit14/replay/README.md).
The runner verifies the 27 fit03 project files, the full fit03 and fit14
netlist evidence trees, the published fit14 RTL proof inputs, the library digest
and the corrected system source manifest. It reconstructs separate HDL
directories for fit14 and fit03. It certifies the shared fit14 RTL books
used to establish the common source configuration and tape model, along with
the fit14 transmitter and other shared prerequisites.

Run in this directory with a new, space-free work directory.

```sh
export ACL2_SYSTEM_BOOKS=/absolute/path/to/corrected/books
export SBCL_USER_ARGS='--control-stack-size 2048 --dynamic-space-size 16384'
python3 -I -B replay.py --acl2 /absolute/path/to/saved_acl2 \
  --evidence /tmp/stories260k-fit03-evidence/evidence --board-examples /path/to/sipeed \
  --primitives /path/to/gw5a/prim_sim.v --work /tmp/stories260k-fit03-source
```

Use `--prepare-only` to verify and prepare the inputs before certification.
The work directory contains the source SHA-256 inventory, certification logs,
and a fresh ACL2 readback of the theorem formula, rule classes,
loaded book identities, and approved trust tags. The source model
uses digital Gowin simulation models, including a normalized PLL parameter
binding. It treats qualified PLL lock as an input and GSR as released.
Each history row supplies one qualified-reset and RX pair for both half-cycle
evaluations. Pulses entirely between samples fall outside this model.
Certification uses ACL2 8.7 with the corrected VL/SV lowering and FGL.
ACL2 checks the LRAT certificates from CaDiCaL.

The cumulative independent release replay certified the final six books
over previously
replayed, hash-checked dependencies. A fresh ACL2 process checked 1,828 named
events, the top-level formula, rule classes, and approved trust-tag origins.
The load audit checked 1,541 project and 1,058 system book identities.

## Vocabulary scores and the fixed reference

The [eight-clock retirement proof](source-head-slot-trace.lisp) follows eight
actual configured source clocks from the given saved state. When the measured
head observations show one released PC 99 slot at the given row and column,
and the saved dot and activation are defined at their declared widths, the
slot updates that physical dot row with the low 40 bits of the trained
multiply-add. At column 63 the [slot retirement theorem](source-head-slot-retirement.lisp)
also exposes the computed score on the measured retirement contacts.
The [normalization frame](source-head-normalization-frame.lisp)
preserves every saved activation word across each released head prefix with
live cursor bounds and quiet fault checks.

The [clear slot theorem](source-head-clear-slot.lisp) checks that eight
released PC 98 clocks write zero to the selected physical row, preserve
the other rows, and preserve the normalization bank. The
[trained coefficient check](source-head-tied-weight-image.lisp) relates
each address `64 * row + column` in the authenticated weight image to the
matching entry of the fixed reference embedding tensor. The
[head schedule](source-head-slot-schedule.lisp) connects the measured
coordinates in each eight-clock slot to the extracted cursor. The
[cursor offsets](source-head-clock-offsets.lisp) and
[history split](source-head-split-history.lisp) track the actual saved state
and release condition across successive pin segments. The
[logit frame](source-head-row-frame.lisp) preserves each row that receives
no retirement. On the final retirement of a row, the
[score port theorem](source-head-slot-score.lisp) equates the word offered
to the sampler with the word stored in that row. Given 64 released
PC 99 slots in order for one row, an initially zero dot, and the fixed
reference normalization words, the [physical row theorem](source-head-row-reference.lisp)
proves that the stored signed dot is exactly the trained reference logit.
The [clear phase](source-head-clear-phase.lisp) proves all 512 released
row clears preserve every final-normalization word. The
[PC 99 entry theorem](source-head-cleared-entry.lisp) obtains the cleared
bank and the release condition for the MAC suffix from the first 4,096
clocks of the complete released head. The
[head observer endpoint](source-head-live-pin-prefix.lisp) reaches the
configured saved state after each released prefix within the cursor budget.

The [physical row emission theorem](source-head-row-reference-emission.lisp)
starts from a row with a zero accumulator and matching normalization.
For its 512 released clocks, it proves that the sampler sees no score write
in the first 511 clocks and receives the exact signed reference score for
that row on the final clock. A [row boundary theorem](source-head-mac-phase-clock-boundary.lisp)
derives the released suffix and saved cursor after each row, and the
[row frame theorem](source-head-mac-row-frame.lisp) preserves the unaddressed
logit words. The [clear clock theorem](source-head-clear-quiet.lisp) proves
that the preceding 4,096 released clear clocks send no scores to the sampler.
The [complete score theorem](source-head-complete-score-stream.lisp)
composes the clear clocks and all 512 rows on the actual pin history.
At PC 98 it requires the saved final-normalization bank to match the
fresh reference for the supplied tape. It derives the score values at
the sampler port from that bank and the trained weight image.

For the fixed reference, the [cache shadow](reference-sampled-core-shadow.lisp)
starts from a valid idle cache for the sampled transaction's current tape. It
uses a logical greedy comparison plan over that same tape, extending the
shared computation with the two greedy selection blocks. Each active
reference clock preserves agreement with the fresh canonical computation
outside the dirty addresses. The [fitted-site theorem](reference-sampled-fitted-site.lisp)
identifies the fresh block and prefix at an aligned logical cursor. This
gives the numerical reference for the physical pre-head work. The
[scalar width theorem](reference-sampled-scalar-contract.lisp) applies the
original scalar bounds to that aligned sampled transaction for any tape of
nine-bit vocabulary tokens. The [reference history theorem](reference-sampled-tape-history.lisp)
proves the vocabulary bound from reset. The
[reference head boundary](reference-sampled-head-boundary.lisp) identifies
the fresh final normalization at the reference PC 98 entry and shows how the
512 logits in the reference head determine the fresh seeded sample.

The [physical clock theorem](source-core-full-phase-step.lisp) connects low
and high phase transitions of the two real services. When the cores enter
with matching saved words at the low phase and matching live ports and
configuration at each phase, with a defined pre-head program counter at both
phases, the resulting saved core projections agree. The
[configuration theorem](source-core-phase-configuration.lisp) supplies
agreement on the fixed words for both phases under the common configuration.
The [low-phase projection](source-core-saved-low-phase.lisp) preserves the
sampled core's entering saved words when it adds the clock and live inputs.
The [parent port check](source-core-parent-inputs.lisp) resolves the seven
nonweight inputs through both actual service hierarchies. The
[work observer comparison](source-core-pre-head-observations.lisp) proves
that both services report the same bound work contacts before PC 99 when
their saved core words, configuration and live inputs agree.

The [paired pre-head history](source-core-physical-pre-head-run.lisp)
preserves agreement of the two actual saved cores while the seven parent
probes agree at both half-clocks and the sampled PC is defined below 99.
The common saved-state projection fixes every word of the
[14 scratch banks](source-core-scratch-inputs.lisp), including the
[final-normalization words](source-core-normalization-transfer.lisp)
that the vocabulary head uses. The [physical tape fetch theorem](source-tape-physical-fetch.lisp)
shows that a measured fetch at an occupied tape address latches the
matching logical token into the physical core input. Its hypotheses
include the saved tape relation and the primitive port widths.
The [launch fetch theorem](source-core-saved-tape-intake.lisp) applies
this result at PC 0 from the saved launch cursor at the corresponding
tape position. The [normalization write theorem](source-normalization-saved-alu.lisp)
ties the physical saturation issue to the signed reference value and
ties the retiring lane write to the saved simple ALU word. The [gain
port theorem](source-normalization-gain-port.lisp) identifies the trained
gain read by each of the 64 lanes at PC 94. The [pre-head decoder
theorem](source-pre-head-decode.lisp) matches the reference opcode, loop
shape, and weight mode. The [launch cursor
theorem](source-pre-head-saved-cursor.lisp) binds the ten physical saved
words on a measured accepted launch. The [controller formula
check](source-pre-head-cursor-formula.lisp) proves that the extracted
cursor equations with released and fault-free inputs implement the shared
controller formula before PC 98. Separate [physical issue and
retirement checks](source-pre-head-issue-controls.lisp) identify the
measured issue and store gates. The [wide-product
checks](source-pre-head-product-clocks.lisp) cover the operand latches,
signed multiplier, accumulator, hold clocks, and result selection at their
measured contacts. The [scalar-bank
theorem](source-pre-head-scalar-banks.lisp) binds the nine stored scalar
values and their operand latches to the actual source ports and identifies
the scalar written at retirement. The [iterative-engine
probes](source-pre-head-engine-probes.lisp) bind the divider and square-root
contacts to the measured phases of the compiled service transition.
The [simple ALU theorem](source-pre-head-simple-alu.lisp) checks issue,
hold, and result selection with just the operands the selected
instruction consumes. The [saved product
theorem](source-pre-head-saved-product.lisp) carries the wide multiply,
MAC, and MSUB result through to retirement, and the [signed operand
theorem](source-pre-head-product-reference.lisp) gives its fixed-point
reference value when the operands fit the multiplier lanes. The
[iterative requests](source-pre-head-engine-wiring.lisp), [saved engine
transition](source-pre-head-iterative-clocks.lisp), and [response
selection](source-pre-head-engine-response.lisp) bind the physical
divider and square-root ports, prove their per-clock register transition
when reset is released, and identify the result selected by the core.
The [pre-head slot step](source-pre-head-cursor-step.lisp) gives the
successor of the measured ten-word cursor on released clocks with quiet
fault checks. The [fault check](source-pre-head-fault-checks.lisp) checks
all binary handshake contacts and identifies the required ready, valid,
range, and fault conditions for the selected operations. The [iterative
schedule](source-pre-head-iterative-schedule.lisp) proves the per-age
square-root and divider register recurrence when their measured inputs
match the released slot. The [operand muxes](source-pre-head-operands.lisp)
and [weight, tape, and scratch addresses](source-pre-head-address-ports.lisp)
match the reference tables at all 98 pre-head program counters. Rotary
and exponential accesses have their own port obligations.

The [reference saturation theorem](reference-final-normalization-retirement.lisp)
identifies the value retiring at PC 97 with the corresponding lane of the
completed reference normalization. The [physical bank frame](source-normalization-bank-frame.lisp)
identifies the only clock in PC 90–97 that can write a normalization lane.
The [completed prefix theorem](source-normalization-completed-prefix.lisp)
extends the matching lanes when the retiring physical value agrees with
the reference. Once all 64 lanes agree, it establishes the normalization
relation required at PC 98.

The [sampled cursor refinement](source-pre-head-reference-cursor.lisp)
connects an accepted launch to the reference plan and proves that the
physical cursor and cached reference advance together on a released clock
with quiet fault checks. An aligned pre-head cursor with a two-block
greedy reduction tail still has an [active sampled reference
transaction](source-pre-head-reference-plan-live.lisp). The sampled
transaction at this cursor equals the transaction on the fresh numerical
prefix for the same tape. The [pre-head history theorem](source-pre-head-reference-prefix.lisp)
keeps the two cursors aligned across any released prefix with quiet fault
checks. The reference advances by the exact number of hardware clocks.

The [iterative operation step](source-pre-head-iterative-operation-step.lisp)
uses the measured clock controls and request ports to advance the
mathematical square-root or divider slot. The operand buses need to agree
at issue, and the [measured retirement
theorems](source-pre-head-iterative-retirement.lisp) relate the saved
responses to the integer root or the rounded quotient for a nonzero divisor.
The [scalar fetch checks](source-final-normalization-scalar-enables.lisp)
identify which normalization instructions sample the sum of squares,
denominator, and working scalar `a`. The [reference division
retirement](reference-final-normalization-division.lisp) identifies the
scalar that the next saturation uses, and the [physical lane
retirement](source-final-normalization-retirement.lisp) extends the bank
invariant when the measured result equals that saturation transaction.

The [normalization port checks](source-final-normalization-control-ports.lisp)
derive the lane and retirement gate from the saved source cursor and
decoded instruction. The [activation-bank theorem](source-final-normalization-x-read.lisp)
shows that PC 90–97 preserve the preceding activation bank and that the
square and gain instructions fetch the selected lane. The
[division operands](reference-final-normalization-division-operands.lisp)
fit the 64-bit numerator and 48-bit denominator registers, and the reference
denominator is positive on nonempty legal tapes. The [divider fetch
theorems](source-final-normalization-divider-fetch.lisp) connect the physical
scalar reads to the divider issue ports. The [divider retirement
theorem](source-final-normalization-divider-retirement.lisp) gives the
exact reference word when the real engine reaches the terminal state
for those operands. The [division-to-saturation proof](source-final-normalization-division-to-saturation.lisp)
traces that word through the saved scalar and onto the next issue bus.
With the reference operand and measured slot controls, the [saturation
slot theorem](source-final-normalization-alu-slot.lisp) advances the
matching bank by one lane. The [lane count](source-final-normalization-lane-count.lisp)
counts each of these writes and reaches 64 at PC 98.

The [fast clock proof](source-final-normalization-fast-clock.lisp) derives
quiet fault checks and the next cursor from the released reset and cancel
contacts at the six fast instructions. The
[physical activation operand proof](source-final-normalization-activation-operands.lisp)
follows the selected activation through the fetch clock and sign extension
onto the square and gain issue buses. The [sum clear
slot](source-final-normalization-clear-sum.lisp) issues a literal zero,
holds the ALU result, and retires it to the physical sum register. The
[numerator and denominator formulas](reference-final-normalization-inputs.lisp)
identify the reference divider operands with the two gain products and the
integer root of the biased, scaled sum of squares.

The [eight-clock clear](source-final-normalization-clear-slot.lisp) starts
the physical square scan with a zero sum. The [square scan](source-final-normalization-square-scan.lisp)
then follows 64 consecutive eight-clock rows and ends at the bias instruction
with the exact sum of squares in the physical register. It starts with the
physical activation bank matching the reference and uses the actual reset
and cancel contacts to delimit the released history.

The [bias and scale slots](source-final-normalization-fast-slots.lisp)
write the reference radicand and scaled numerator from the corresponding
saved scalar. The [gain slot](source-final-normalization-gain-slot.lisp)
fetches the trained coefficient for the saved lane, captures that lane's
signed activation, and writes the exact first product. The
[root and divider slots](source-final-normalization-slow-slots.lisp)
follow complete 128-clock pin histories through physical writeback, with
typed idle engine state and matching saved operands at slot entry.

The [divider issue proof](source-final-normalization-divider-issue.lisp)
binds the captured numerator and denominator to the actual issue buses. The
[divider run](source-final-normalization-divider-run.lisp) then connects a
released measured prefix and terminal clock to the reference quotient. The
[normalization prefix](source-final-normalization-work-prefix.lisp) preserves
the completed-lane invariant across the schedule when PC 97 retires the correct
words. The [normalization-to-commit
proof](source-final-normalization-sample-commit.lisp) uses that invariant in
the physical head and seeded sampler, with its entry and release conditions
stated explicitly.

On a [released head and sampler run](source-head-seeded-commit.lisp), the
physical tape commit selects the reference sample of the measured score
vector and advances the running generator from its state at head entry.
This requires the defined generator words and ordered scores specified by
the theorem, along with its release and commit conditions.

The [score stream theorem](source-head-reference-score-stream.lisp) gathers
the measured signed score words into the reference vector when the indexed
writes match the reference rows. The [score effect
observer](source-sampler-score-effects.lisp) also matches a measured accepted
write and the post-edge running maximum to the reference score update. Under
the measured stream premise, the
[fresh sample commit theorem](source-head-fresh-sample-commit.lisp) gives the
fresh reference token for the whole supplied tape, the physical token write,
and the resulting generator words. It proves that the shipped 4,096 ROM
entries cover every reference mass lookup.
The [combined head and commit theorem](source-head-normalized-sample-commit.lisp)
derives the score-stream premise from matching final-normalization words
at PC 98. The release, saved sampler, and tape-port hypotheses remain
explicit in the statement.

## Opening activation bank and normalization boundaries

The [opening theorem](source-opening-ready-bank.lisp) follows 520 released
clocks from PC 0, through the physical tape read and all 64 trained embedding
writes, to PC 2. The tape word agrees with the logical tape at the incoming
position. The saved idle sampler state supplies the tape-write conditions
needed by the synchronous read, and the resulting physical activation bank
agrees with the first two blocks of the reference position program. The
[layer square-slot theorem](source-layer-normalization-square-slot.lisp)
then checks one row at either layer square-accumulation instruction. It
uses the defined saved sum and activation at entry and preserves the bank.

The [final root prefix](source-final-normalization-root-prefix.lisp)
follows 656 released clocks from PC 90 to PC 94. Given a matching activation
bank and a typed idle root engine, it derives the physical reference
denominator and preserves all 64 activations. The
[gain and scale theorem](source-final-normalization-two-products.lisp)
produces the encoded numerator in 16 released clocks from the selected
activation and the trained gain. The
[divider idle theorem](source-final-normalization-divider-idle.lisp) proves
that the 128-clock divider retires the exact quotient and restores the
typed idle state. The [saturation slot](source-final-normalization-saturation-slot.lisp)
extends the completed normalized prefix by one lane from a matching saved
quotient. The statements give the physical inputs required at each boundary.

## From final normalization to sample commit

The [final-normalization theorem](source-final-normalization-head-entry.lisp)
starts with the activation bank at PC 90 and follows 10,384 released clocks
through the square sum, bias, root, trained gain, division, and saturation.
It produces all 64 reference activation words for the vocabulary head. The
[combined theorem](source-normalization-to-fresh-sample.lisp) continues
through the physical head and sampler, and identifies the committed token,
the single tape write, and the updated generator with a fresh reference
sample on the pre-commit tape. The combined statement requires the matching
PC 90 activation bank, typed idle arithmetic and sampler states, released
clock segments, and the stated commit-port conditions.

The reference permits STEP with up to 128 context tokens. The
[capacity commit](source-tape-capacity-commit.lisp) proves that the physical
sampler then writes the selected token at backing address 128 and preserves
all earlier words. The [post-commit interlock](source-tape-after-capacity.lisp)
blocks APPEND and STEP at stored length 129 while DONE is low. With the
[measured parser inputs](source-after-capacity-counters.lisp), the length and
cached length hold at 129 and 128 until reset or CLEAR. The
[reference invariant](reference-sampled-tape-capacity.lisp) checks the
same capacity bounds across arbitrary reference pin histories.

The [earlier layer RMS stage](source-layer-normalization-ready-gain.lisp)
derives the positive reference denominator at PC 6 or 63 from a matching
activation bank and a typed idle root engine. Its
[first gain intake](source-layer-normalization-gain-intake.lisp) checks the
physical activation and trained coefficient reads. The
[ordinary scratch transition](source-pre-head-scratch-transitions.lisp)
checks all 14 ordinary arrays under the stated address bounds, including the
old-word read and the frame for all unwritten words.

## Logical tape, layer division, and ordinary scratch memory

The [logical tape theorem](source-normalization-to-logical-sample.lisp)
starts at the saved PC 90 state. With matching activations and tape, the
specified idle engines, released pins, and the stated tape-port and counter
conditions, it follows the physical source through final normalization,
all 512 vocabulary scores, and the sampled commit. The resulting physical
tape represents the old logical tape extended by the fresh reference token.
The installed seeds are preserved and the generator advances once.

The [layer gain](source-layer-normalization-gain-product.lisp),
[scale](source-layer-normalization-gain-scale.lisp), and
[divider slot](source-layer-normalization-divide-slot.lisp) theorems follow
the physical early and late layer RMS instructions from their stated entry
states. The divider runs for 128 released clocks, writes the encoded
reference quotient, restores the typed idle engine, and preserves the
defined denominator and activation bank.

The [scratch address checks](source-pre-head-scratch-reference-addresses.lisp)
cover the 14 ordinary arrays at all 98 pre-head instruction sites. The
[sampled reference clock](reference-sampled-scratch-clock.lisp) tracks
which scratch words the current plan has initialized. From an empty set
of initialized words, the [physical scratch invariant](source-pre-head-scratch-invariant.lisp)
requires no agreement for old ordinary array contents. A ready intake
uses the reference bits of each requested word. A
[released pre-head clock](source-pre-head-scratch-preservation.lisp)
preserves agreement for all marked words if the retirement bus carries
the corresponding reference result.

## Layer normalization and sampled pre-head memory

The [layer RMS theorem](source-layer-normalization-complete.lisp) covers
all 10,384 released clocks at either layer normalization site. From the
stated matching activation bank and idle arithmetic engines, the measured
hardware produces all 64 words of the fixed-point reference RMS plan,
preserves the activation bank, and reaches the expected cursor. The
[layer root theorem](source-layer-normalization-root-slot.lisp) also
proves that the consumed square-root engine returns to a typed idle state.

The [cache launch and park proof](source-pre-head-cache-launch-and-park.lisp)
shows that cold launch requires no facts about old cache bits. Warm launch
preserves the required words of the cached prefix. The
[combined memory invariant](source-sampled-pre-head-memory-clock.lisp)
tracks marked ordinary array words and ready key/value cache bits through
each released clock, given agreement on its retirement value and quiet
engine checks. For [fetch and wait clocks](source-sampled-pre-head-intake-memory.lisp)
the proof derives these conditions.

The [ordinary operand proof](source-sampled-pre-head-reference-scratch-issue.lisp)
uses the widths of the fresh reference computation to identify actual
issued scratch words. The [cache operand proof](source-pre-head-cache-sampled-issue.lisp)
uses the physical read through the wait clock and the signed reference
word at the two cache-reading MAC sites. The
[reference instruction clock](reference-sampled-instruction-clock.lisp)
specifies the ordered effects of a pre-head transaction and the fields
that are preserved until retirement.

The [simple instruction proof](source-sampled-pre-head-simple-state.lisp)
covers COPY, ABS, SAT, ADD, SUB, MAX and SIGN-SELECT after the opening tape
intake. Given a matching entry and eight released, uncancelled pin clocks, the
observed fetch, wait and issue clocks deliver the sampled reference operands,
the retirement clock writes the corresponding result, and the two saved states
preserve the cursor, scratch, scalar and cache relations. The
[operand inventory](source-sampled-pre-head-simple-operand-coverage.lisp)
checks all required sources for this instruction class. The
[fast prefix theorem](source-sampled-pre-head-fast-history.lisp) preserves
the transaction and the memory relation before retirement.

The [trained projection slot proof](source-sampled-pre-head-projection-state.lisp)
covers all seven narrow projection sites. From a matching entry and the eight
released, uncancelled clocks, it ties the exact trained ROM coefficient and the
sampled reference accumulator and activation to the physical issue ports. The
checked pipeline retires their signed multiply-accumulate result. The retirement
clock preserves the sampled memory invariant and the marked physical scalars.

The [configured rotary read proof](source-configured-rotary-read.lisp) checks all
1,024 fixed sine and cosine words and the measured ROM read or hold transition.
The [address proof](source-sampled-pre-head-rotary-coordinate.lisp) relates the
physical word index to the reference tensor key at the eight rotary sites.
The [observed fetch proof](source-pre-head-rotary-fetch-effect.lisp) identifies
the exact signed ROM read in the ordered observer, and the
[rotary intake proof](source-sampled-pre-head-rotary-intake.lisp) follows the
word through the disabled wait clock to its numbered issue slot.

The [wide product proof](source-sampled-pre-head-wide-state.lisp) covers MUL,
MAC and MSUB outside the seven narrow projections. At a matching entry with
eight released, uncancelled clocks, the
[numbered operands](source-sampled-pre-head-wide-intake.lisp) match their sampled
reference values and fit the signed pipeline lanes. The
[retirement proof](source-sampled-pre-head-wide-slot.lisp) gives the measured
store strobe and result, and the successor preserves the sampled memory
invariant and marked scalar state.

The [exponential lookup proof](source-sampled-pre-head-exponential-intake.lisp)
follows the first two released clocks at sites 48 and 76. The physical scalar
fetch provides the signed clamp operand and the configured 4,097-word ROM
returns the sampled transaction's result with a valid response and no response
fault. The [range proof](source-pre-head-exponential-range.lisp) gives the
conditions under which the sticky range flag stays clear. The
[issue proof](source-pre-head-exponential-result-word.lisp) shows that a valid
31-bit exponential result is captured exactly, and the
[hold proof](source-pre-head-exponential-hold-prefix.lisp) carries the
instruction from after issue up to retirement.

The [completed exponential slot](source-sampled-pre-head-exponential-state.lisp)
follows the released, uncancelled fetch, request, issue, hold and store clocks
at both lookup sites. Given a matching entry memory state and a safe
exponential response, the actual result at retirement is the sampled
reference word, and the successor preserves the sampled memory invariant and
marked scalars. The [reset-to-release proof](source-pre-head-exponential-reset-release.lisp)
establishes a safe response on the first released clock following asserted
reset. The [exponential read observer](source-pre-head-exponential-read-effect.lisp)
binds the physical request, clamped address and returned word to the ROM
read row in the observer.

For division and square root, the
[numbered intake proof](source-sampled-pre-head-iterative-intake.lisp)
binds the measured operands to their sampled reference operands. The
[issued word theorem](source-sampled-pre-head-iterative-issue-words.lisp)
gives the fitted operand widths at issue under the stated radicand and
divisor conditions. The
[iterative prefix theorem](source-sampled-pre-head-iterative-history.lisp)
keeps the sampled memory and engine state aligned through the released
pre-retirement clocks. The
[retirement theorem](source-pre-head-iterative-result.lisp)
proves the exact result word, quiet fault checks and typed idle engines
on the actual retirement clock from the matching terminal state.

The [iterative operand domain](source-sampled-pre-head-iterative-domain.lisp)
follows from the aligned sampled reference state at every fitted pre-head
divider and square-root site. The [complete 128-clock slot](source-sampled-pre-head-iterative-state.lisp)
starts with a matching sampled memory and idle engines, returns the encoded
reference result on the physical store clock, preserves the complete memory
relation, and restores both engines to typed idle. Its
[pre-retirement prefix](source-sampled-pre-head-iterative-prefix-entry.lisp)
also applies to finite released, uncancelled histories that stop before store.

On the exponential wait clock, the [physical indexed read](source-sampled-pre-head-exponential-read-clock.lisp)
matches the corresponding sampled reference effect, including its owner, key
and word. The [compiled ordinary-work gates](source-pre-head-wait-work-gates.lisp)
are all low at this clock. The indexed ROM enables and the service tape write
remain available through their own physical controls.

At the two fitted exponential sites, the
[wait-clock observer theorem](source-sampled-pre-head-exponential-wait-effect.lisp)
matches the complete ordered core effect list to the indexed read of the
sampled reference. It rules out additional work on this clock while the two
iterative engines are idle. At the embedding site, the
[physical token latch theorem](source-sampled-pre-head-embedding-wait-token.lisp)
identifies the measured wait-clock token operand with the exact token from the
aligned sampled tape.

The [hold-clock observer theorem](source-sampled-pre-head-hold-effect.lisp)
matches the empty reference effect list on clocks 3 through 6 of a released
noniterative pre-head instruction.

The [complete embedding wait-clock theorem](source-sampled-pre-head-embedding-wait-effect.lisp)
shows that the measured core record consists of the corresponding reference
ROM read of the weight coefficient indexed by the tape token.

The [noniterative issue observer](source-pre-head-fast-issue-observer.lisp)
uses the reference opcode at the measured issue clock. The
[iterative issue observer](source-pre-head-iterative-physical-issue.lisp)
reports the selected divider or square-root engine only when it physically
starts that operation. Establishing the complete record also requires
the measured operand values and logical destination key.

The [arithmetic issue destination theorem](source-sampled-pre-head-issue-destination.lisp)
recovers the exact sampled transaction's logical destination from the
measured issue port and its fitted bank layout. The
[opcode theorem](source-sampled-pre-head-observed-issue-opcode.lisp)
connects the measured opcode to that same transaction. The
[raw issue record theorem](source-pre-head-observed-issue-record.lisp)
shows there are no additional core memory effects on the issue clock.
The [ordered argument theorem](source-pre-head-observed-arguments.lisp)
combines the earlier measured read addresses with the issued words. Its
role and value hypotheses remain explicit.

The [operand-role check](source-pre-head-observer-reference-roles.lisp)
proves that all 98 pre-head sites select the reference operand order and
direct operand count, including separate roles for the indexed ROM reads.

The [issue record composition](source-sampled-pre-head-observed-issue-effect.lisp)
matches the measured issue to the complete sampled reference record when
the observed launch class and the measured operand history agree.

The [numbered operand theorem](source-pre-head-issued-word-index.lisp)
reduces recovery of the ordered issue arguments to their numbered physical
words. The embedding observer identifies both the [activation lane](source-sampled-pre-head-observed-embedding-lane.lisp)
and the [signed trained coefficient](source-sampled-pre-head-observed-embedding-word.lisp)
from the sampled reference instruction. The replay checks that the observer
uses the original [scalar enable](source-pre-head-observed-scalar-enables.lisp)
and [scratch array](source-pre-head-observed-array-ports.lisp) probes.

The [opening tape read theorem](source-pre-head-observed-tape-read.lisp)
connects the observer's physical address and data probes to the exact tape
position and token at the live program-entry read.

The [scalar fetch theorem](source-pre-head-observed-scalar-read.lisp)
identifies the observed row for each requested marked scalar bank with its
ready reference key and signed value.

The [ordinary fetch theorem](source-pre-head-observed-ordinary-fetch.lisp)
identifies the observed row for a requested marked scratch key with that key
and its signed value.

The [numbered scalar fetch theorem](source-sampled-pre-head-observed-scalar-role.lisp)
ties those physical rows to the corresponding entries in the sampled
transaction's ordered argument list.

The [retirement gate theorem](source-pre-head-retirement-read-gates.lisp)
checks that the exact RTL observer sees no core memory read enable and no
combinational issue enable at ages 7 and 127. The [observer write theorem](source-pre-head-observed-retirement-record.lisp)
shows how the physical write rows determine the core record when there are
no read rows or arithmetic launches.

The [released retirement observer](source-pre-head-released-retirement-record.lisp)
projects the core write rows with neither extra read rows nor engine launches
when the physical engines return to their typed idle states. The
[ordinary scratch write controls](source-pre-head-observed-array-writes.lisp)
are tied to the fitted strobes and addresses. The [scalar write observer](source-pre-head-observed-scalar-writes.lisp)
uses the actual post-edge register and the checked per-instruction destination mask.
The [numbered scratch fetch theorem](source-sampled-pre-head-observed-ordinary-role.lisp)
connects measured scratch reads to the ordered sampled-reference arguments.

The [ordinary](source-pre-head-observed-ordinary-retirement.lisp) and
[scalar](source-pre-head-observed-scalar-retirement.lisp) lane theorems identify
the write row on the selected bank and establish an empty row on each
unselected bank. The [reference width theorem](source-sampled-pre-head-retirement-widths.lisp)
justifies the signed decoding on the selected lane.

The [cache observer proof](source-pre-head-cache-observer-bus.lisp)
connects the core observer's probes to the actual primitive bus equations
on all 64 key and value bit planes.

The [complete local retirement proof](source-sampled-pre-head-local-retirement.lisp)
combines the measured scalar and scratch writes. It reports the exact sampled
reference write for a local destination and an empty local write list for a
packed key or value destination.

The [packed cache port proof](source-pre-head-cache-observer-write-vectors.lisp)
checks the measured enable and address vectors and puts the individual data bits
in physical lane order. The [sampled cache-copy width proof](source-sampled-pre-head-cache-retirement-width.lisp)
shows that the selected reference key and value words fit signed 16-bit storage.

The [pre-head retirement event theorem](source-sampled-pre-head-observed-retirement-effect.lisp)
combines the scalar, scratch, key and value rows. At a reached retirement
with a matching result and typed idle successors, the exact measured core
effect equals the sampled reference write event.

The [physical read lookup proof](source-pre-head-special-read-lookup.lisp)
shows that another memory lane cannot shadow the measured ROM or tape row.

The [local fetch inventory proof](source-pre-head-local-fetch-inventory.lisp)
shows that a released fetch clock reports only the distinct local banks
required by its instruction template.

The [tape read proof](source-sampled-pre-head-observed-tape-role.lisp) provides the logical token at the fitted opening tape position.

The [rotary read proof](source-sampled-pre-head-observed-rotary-role.lisp) reports the exact reference sine or cosine at its numbered operand.

The [trained weight read proof](source-sampled-pre-head-observed-trained-role.lisp) reports the signed reference coefficient at the direct trained fetch sites.

The [packed cache read controls proof](source-pre-head-cache-observer-read-controls.lisp) checks the read-enable and local address on every physical cache bit plane.

The [packed cache data theorem](source-pre-head-cache-observer-read-matches.lisp)
shows that the selected saved cache word equals the initialized logical
reference word under the cache invariant.

The [age-zero write theorem](source-pre-head-fetch-write-rows.lisp)
checks that the measured first fetch produces no core write rows. The service
observer handles tape writes through their own port.

The [intake engine theorem](source-pre-head-intake-idle-engines.lisp)
keeps both typed idle engines unchanged during ages zero and one. The physical
observer sees their busy words stay low on both sides of those edges.

The [ROM and tape gate theorem](source-pre-head-fetch-rom-tape-enables.lisp)
checks that the first fetch enables only the designated direct reads.

The [fetch record theorem](source-pre-head-fetch-record-composition.lisp)
combines the matching numbered operands in program order under its coverage,
row typing and quiet write and issue premises.

The [complete fetch bank inventory proof](source-sampled-pre-head-direct-fetch-inventory.lisp)
relates the measured scalar, scratch, packed cache, tape and ROM read rows to
the distinct physical bank names required by the current direct operands.

The [numbered operand proof](source-sampled-pre-head-fetch-argument-values.lisp)
identifies each direct pre-head operand in the measured first-fetch record.
It uses the exact saved tape, cache and scratch relations for that clock.

The [first-fetch record theorem](source-sampled-pre-head-released-fetch-record.lisp)
uses those operand values to match the complete ordered core effects on the
first clock of each pre-head instruction, under the reached-state relations.

The [iterative hold gates](source-pre-head-iterative-hold-gates.lisp)
and [launch observer](source-pre-head-iterative-hold-launches.lisp) check that
the divider and square-root instructions neither enable a core read or write
nor start another engine while waiting to retire. The age-seven check uses
the actual instruction sites because fast instructions can retire at that age.

The [active service memory proof](source-sampled-core-service-memory.lisp)
carries the sampled core invariant to the UART-aware service successor.
The [CLEAR contact proof](source-sampled-service-clear-control.lisp) ties
the measured service CLEAR and core cancel contacts to the reference parser
under the receiver and packet-header relations.

The [first-fetch service history theorem](source-sampled-pre-head-first-fetch-service-history.lisp)
matches the released UART and core record and relates the observer's saved
direct-read rows to the successor reference transaction.

The [wait-clock theorem](source-sampled-pre-head-wait-after-service-fetch.lisp)
matches the measured clock after a released fetch to the actual reference
service successor. It covers the indexed embedding and exponential reads
as well as clocks with no indexed read.

The [wait-clock service history theorem](source-sampled-pre-head-wait-service-history.lisp)
saves the complete ordered operand history for issue and matches the
observable service record under the released-clock state relations.

The [two-clock intake theorem](source-sampled-pre-head-intake-service-pair.lisp)
matches both released service records and carries the reference transaction,
ordered read history, working state and UART alignment into issue.

The [issue operand theorem](source-sampled-pre-head-complete-observed-issue-words.lisp)
uses the checked 98-site pre-head operation table to prove that the actual
issue ports carry the complete, ordered reference argument list. The proof
covers the opening tape token, the embedding and exponential ROM responses,
the two iterative engines and both the wide and narrow product paths.

The [three-clock service prefix theorem](source-sampled-pre-head-service-issue-prefix.lisp)
uses the measured operands and matched packet state to establish matching
fetch, wait and issue records for the released prefix.

The [hold-clock theorem](source-sampled-pre-head-hold-service-state.lisp)
matches the released service record at each intermediate arithmetic clock.
It advances the actual controller and selected engine registers while
preserving the active transaction, related memories, UART state and the
sampler generator.

The [nonopening fast retirement theorem](source-sampled-pre-head-nonopening-fast-service-retirement.lisp)
derives the arithmetic result from its released pin prefix and matches
the physical write to the reference service record. It assumes the
related service memory and UART state at the retirement boundary.

The [iterative retirement theorem](source-sampled-pre-head-iterative-service-retirement.lisp)
follows the related divider or square-root state through the physical
terminal clock. It matches the ordered write and the service successor
and proves both engines are idle afterward.

The [pin-prefix composition](source-sampled-history-prefix-composition.lisp)
joins matched clock sequences at their exact terminal states. The
[terminal-state projections](source-sampled-history-prefix-projections.lisp)
tie those states to the configured RTL and sampled reference executions.

The [issue-state prefix theorem](source-sampled-pre-head-issue-state-prefix.lisp)
proves the related age-three memory, selected arithmetic engine, UART
and owner state from the actual fetch, wait and issue pin sequence.

The [hold-prefix theorem](source-sampled-pre-head-hold-prefix.lisp)
composes the physical intermediate clock argument up to the exact
terminal age. It proves the matching service history for released
clocks whose measured packet headers match the reference.

The [opening service retirement theorem](source-sampled-pre-head-opening-service-retirement.lisp)
uses the actual tape and embedding fetches and measured issue and hold
clocks to obtain the exact COPY or embedding write at retirement under
the related service state and release conditions.

The [active tape and generator theorem](source-sampled-working-tape-and-generator.lisp)
maintains the logical tape and installed seed and generator words over
each released, uncancelled pre-head working clock.

The [active parser successor theorem](source-sampled-working-parser-step.lisp)
ties the next saved parser words and SETTINGS deadline to the result of
the actual sampled reference service clock.

The [working command theorem](source-sampled-working-command-state.lisp)
derives the measured parser header and cancel contact from the saved
source and reference state. It preserves their command and parser
relation through an uncancelled working clock.

At final normalization, the [numerical shadow theorem](reference-sampled-normalization-cache-shadow.lisp)
identifies the state computed fresh from the tape. The [scratch readiness theorem](reference-sampled-normalization-entry-marks.lisp)
shows that the aligned sampled plan already requires all 64 activation
lanes at that boundary.

The [activation-bank theorem](source-sampled-normalization-entry-bank.lisp)
connects those reference words to the saved physical bank when the
pre-head memory invariant reaches the final normalization entry and
the numerical cache disagreement set stays within its bound.

The [seeded sample theorem](source-sampled-normalization-entry-to-sample.lisp)
continues from that related memory and command state through the
normalization, score and sampler clocks. Under the measured release
and commit conditions, it identifies the token, tape write and generator
update with the fresh reference sample.

The [parked reset invariant](source-sampled-reset-parked-invariant.lisp)
ties the actual saved state on a reset edge to the empty sampled reference.
The same parked relation allows the 129-word tape that a sample can leave
after processing a 128-token context.

The [fetch and wait theorem](source-sampled-pre-head-intake-command.lisp)
derives the next intake state and packet header. The
[iterative retirement theorem](source-sampled-pre-head-iterative-frame-retirement.lisp)
matches the observed last divider or square-root clock and preserves
the related memory and command state.

The [logical tape handoff theorem](source-sampled-normalization-tape-handoff.lisp)
proves that the actual sampled commit extends the previously matched
tape by the fresh reference winner and saves the next reference
generator words. The theorem starts at related final normalization
and uses the stated clock and release conditions through completion.

The [preterminal sampler clock theorem](source-sampled-active-sampler-command-state.lisp)
derives physical release from the matched command state when the
reference has no CLEAR. It preserves the parser, idle serializer,
tape, cache counters and generator while the physical and reference
samplers each consume one clock. The sampler operand and event
relations are separate proof obligations.

The [sampler history proof](source-sampled-active-sampler-command-history.lisp)
derives physical release across a binary reference-released prefix.
After 3,137 clocks, the [terminal boundary](source-sampled-terminal-command-boundary.lisp)
places both machines at their final crossing. The [terminal tape proof](source-sampled-terminal-tape-origin.lisp)
identifies the terminal tape and generator with those at sampler entry
and derives the measured length from the preserved reference tape.

The [seeded tape-commit theorem](source-sampled-normalization-measured-tape-commit.lisp)
derives physical release on every sampler clock, including the final
commit, from the related receiver, parser and transmitter and the
reference history with no CLEAR. The theorem still takes the aligned
sampler entry and the stated normalization and head assumptions.

The [preterminal service record theorem](source-sampled-preterminal-service-record.lisp)
matches UART and ordered sampler work on a released clock whose
operands are related. The [coordinate theorem](source-sampled-sampler-coordinate-alignment.lisp)
derives the phase and live coordinates from the synchronized clocks.
The [physical row theorem](source-sampled-sampler-row-pins.lisp)
preserves all 512 related score and mass rows, using the actual
write and the matching mass on a store.

The [reference head history theorem](reference-sampled-head-score-history.lisp)
proves that the ordered retirement of all 512 signed logits in the
actual reference service installs the score bank and starts the
sampling loop. The theorem assumes the retirement history agrees
with the desired score vector.

The [sampler-entry correspondence](source-sampled-head-sampler-correspondence.lisp)
matches the physical and reference score bank, signed maximum, row
and total at entry. It uses the prepared physical score bank and
the reference service's checked retirement history for those scores.

The [released head correspondence](source-sampled-released-head-sampler-entry.lisp)
uses the two models' exact head runs on the same pins to establish
agreement at sampler entry. From matching normalized activations
and no reset or CLEAR during the head, it derives agreement of all
512 scores, the signed maximum and the initial mass total.

The [mass lookup correspondence](source-sampled-sampler-mass-word.lisp)
proves that both models save the same Q30 word on a released
lookup clock, including the cutoff to zero.

The [sampler register relation](source-sampled-sampler-numeric-relation.lisp)
implies that each preterminal observer reads the reference
operands, including at the draw and multiply phases.

The [numeric sampler entry](source-sampled-released-head-numeric-entry.lisp)
carries the shared saved generator through the paired head runs and
establishes agreement of the numeric sampler registers with exactly
3,138 clocks remaining. This uses a related head entry and released
physical and reference head histories.

The [numeric sampler step](source-sampled-sampler-numeric-successor.lisp)
preserves the related numeric registers on each released preterminal
pin, using the measured inactive write controls and the next generator
words supplied by the command-state relation.

The [terminal sampler contacts](source-sampled-sampler-terminal-contacts.lisp)
derive the observed terminal sampling and tape-write effects from the
related states and release pin. They also prove that the observer
releases its request owner at that edge.

The [terminal UART proof](source-sampled-sampler-terminal-uart.lisp)
starts the same reply byte and token frame as the reference when the
last crossing supplies the verified terminal and packet inputs.

The [preterminal sampler prefix theorem](source-sampled-sampler-preterminal-prefix.lisp)
uses the source observer and reference service cycle on each released
clock before commit. From a related active sampler it proves agreement of
every UART and ordered work record and preserves the full state relation
through the prefix.

The [terminal record theorem](source-sampled-sampler-terminal-record.lisp)
matches the observed UART and ordered work at the last crossing and
starts the reference token frame. The fresh evaluation clause follows
once the last crossing selects the fresh token.

The [terminal saved-tape theorem](source-sampled-sampler-terminal-tape-state.lisp)
proves that the physical tape after the write matches the reference
successor, including a committed token at the 128-token context limit.

The [complete sampler transaction](source-sampled-sampler-complete-transaction.lisp)
matches every observed record on the 3,138 released sampling clocks,
including the fresh seeded commit. Its premises relate the source and
reference at sampler entry and tie that entry to the released source head.

The [head command history](source-sampled-head-command-history.lisp)
uses the measured source clock and reference service cycle to preserve
the receiver, parser, tape, generator and idle serializer during a
related head prefix. The head record theorem gives the order of the
physical core effects and score effects and states the premises for
matching those effects to the reference.

The [commit successor](source-sampled-commit-parked-command.lisp)
enters the same parked command relation established by reset. It
preserves the matching physical tape, parser, seed and running generator
and starts the UART token frame. The reference retains the completed
request number while the physical observer releases ownership.

The [released reply clock](source-sampled-parked-reply-successor.lisp)
matches the service record and advances the UART frame while preserving
the parked command relation, including the saved physical tape and
generator. This applies to each released clock of a related reply.

The [head clock refinement](source-sampled-head-coordinate-refinement.lisp)
identifies the physical clear and tied MAC coordinates from the matching
reference countdown. Each related, released head clock advances the two
coordinates together. At a normalized, related head entry, the
[head timing theorem](source-sampled-head-timing-entry.lisp) establishes
matching numerical sampler state with a 3,138-clock sampling budget.

The [commit cache theorem](source-sampled-commit-cache.lisp) carries
agreement on the computed tape's cache into the next parked request.
The new cached count identifies that prior tape even after the sampled
token has been stored.

The [head-to-sampler theorem](source-sampled-head-to-related-sampler.lisp)
reaches the complete active sampler relation on the actual observation
history from a related, normalized head entry. It carries the request
number, parked engines, command state, scores and seeded generator.

The [completed reference head](reference-sampled-head-cache-readiness.lisp)
has the fresh prior tape’s cache outside the scratch locations written by
the head. The reference also exposes the exact ordered
[COPY](reference-sampled-head-ordered-work.lisp) and
[tied MAC](reference-sampled-head-mac-ordered-work.lisp) effects.

From a related head entry with fresh normalization, the
[head-to-commit theorem](source-sampled-head-then-sampler.lisp) derives
agreement for the full 3,138-clock sampler suffix under released,
uncancelled inputs, including the UART bit and fresh seeded commit.

The [clear-clock observation theorem](source-sampled-head-clear-service-record.lisp)
matches a related released logit-clear clock against the full reference
record, including the immediate COPY issue and selected zero write.

The [head cache handoff](source-sampled-head-cache-handoff.lisp) preserves
physical and reference key/value cache agreement at the sampler entry
when the normalized head starts with the computed tape's cache.

The [synchronized clear proof](source-sampled-head-related-clear-pin.lisp)
derives the ready COPY latch and matching full record from the related
released state, with the same physical and reference row and age.

The [tied MAC fetch](source-sampled-head-mac-contacts.lisp) identifies
the actual dot and activation banks, and ties the fetched coefficient
to its fixed reference ROM entry. The
[issue observer](source-sampled-head-mac-issued-words.lisp) decodes the
three signed words from the saved operand registers.

A [related head clock](source-sampled-head-live-observer-successor.lisp)
advances the synchronized countdown and maintains the command cursor and
request owner while arithmetic remains active.

The [MAC observer](source-sampled-head-mac-observed-core-edge.lisp)
measures the three ordered fetches, trained arithmetic issue, and selected
logit write at their respective clocks. The [read history](source-sampled-head-read-ghost.lisp)
records the measured fetches for the issue.

The [retirement arithmetic](source-sampled-head-mac-retired-word.lisp)
shows that the six live clocks from issue through retirement deliver the
exact signed multiply-add whenever the preceding partial dot satisfies
its per-column bound.

The [clear-prefix theorem](source-sampled-head-clear-history.lisp)
matches every service record across a released related logit-clear
prefix and carries the countdown and latched zero through its final edge.

The [reference clear phase](reference-sampled-head-clear-ram-frame.lisp)
sets all 512 logits to zero and preserves each normalized activation.

The [related MAC scratch step](source-sampled-head-related-mac-scratch.lisp)
identifies the measured slot and shows that only its selected logit
can change, at retirement.

The [per-row bound](reference-sampled-head-mac-prefix-bound.lisp)
advances only the retiring row's column count and proves that every partial
reference dot fits in a signed forty-bit word.

The [paired scratch-memory proof](source-sampled-head-related-mac-memory.lisp)
carries the same physical and reference words across one MAC clock when
the observed retirement equals the reference arithmetic.

The [paired MAC entry](source-sampled-head-mac-entry.lisp)
connects the complete clear run with equal normalized activations and
512 zero logits ready for the first multiply-accumulate.

The [fetch history](source-sampled-head-mac-fetch-history.lisp)
matches the actual read group to the saved operands as they become
available for issue.

The [reference MAC observation theorem](reference-sampled-head-mac-events.lisp)
gives the order and values of all three reads, the issue, the logit write
and the final column's score and maximum effects.

The [pipeline proof](source-sampled-head-mac-pipeline-invariant.lisp)
carries the same fetched words through the measured issue, multiply,
add and hold clocks. The [related observation proof](source-sampled-head-related-mac-events.lisp)
matches the ordered read, issue and retirement events when those words
and the retiring value agree with the reference.

The [score-clock proof](source-sampled-head-mac-score-step.lisp)
checks that only the final column emits score events and matches the
signed maximum update when the saved MAC result and previous maximum
agree with the reference.

The [read-group invariant](source-sampled-head-related-mac-read-history.lisp)
preserves the actual observer's saved reads from fetch through issue.

The [scratch-memory invariant](source-sampled-head-mac-scratch-invariant.lisp)
maintains equality of the physical and reference logits and activations
and bounds each row's partial dot by its retired column count.

The [score and maximum invariant](source-sampled-head-related-mac-score.lisp)
matches the score effects on each released MAC clock and keeps the
physical maximum aligned with the reference after the first score.

The [paired pipeline proof](source-sampled-head-related-mac-pipeline.lisp)
keeps the RTL registers aligned with the actual reference operands and
decodes the physical retirement as the exact signed reference result.

The [MAC clock refinement](source-sampled-head-mac-clock-refinement.lisp)
matches each actual released service record and preserves the combined
arithmetic, memory, score, and observer relation while the head is active.

The [MAC initial-state theorem](source-sampled-head-mac-initial-state.lisp)
establishes the full paired observation invariant from the actual
cleared banks and the first MAC cursor.

The [bounded release prefix](reference-sampled-next-interruption.lisp)
splits the supplied input history at the first sampled reset or reference
CLEAR within its clock budget.

The [MAC history theorem](source-sampled-head-mac-history.lisp)
extends per-clock agreement to every finite released MAC prefix from the
related state, including one that ends partway through an instruction.

The [head parser theorem](source-sampled-head-interruption-header.lisp)
derives the actual header fields from a related live head even when the
incoming clock completes a CLEAR command.

The [head history theorem](source-sampled-head-mac-ready-history.lisp)
starts from the related normalized state, checks the full logit clear
history, and matches every finite released prefix of the MAC phase.

The [head and sampling theorem](source-sampled-head-to-fresh-commit.lisp)
matches the full released service history from the related normalized
state through the fresh seeded commit.

The [CLEAR reentry theorem](source-sampled-clear-reentry.lisp) matches the
actual CLEAR record, restores the empty logical cache and generator, and
returns the physical arithmetic units to their parked states.

The [live head CLEAR theorem](source-sampled-head-clear-interruption.lisp)
derives the physical command header from the active paired state and
proves matching invalidation and generator rewind on the interruption.

The [related STEP launch theorem](source-sampled-step-related-launch.lisp) matches
the decoded launch clock and begins at the first instruction for the uncached
suffix. It establishes request ownership and the physical memory invariant.

The [pre-head intake and issue theorem](source-sampled-pre-head-related-issue-prefix.lisp)
matches the two intake clocks and the issue clock, then establishes the
arithmetic hold state from the measured source and reference successors.

The [interrupted MAC history theorem](source-sampled-head-mac-interrupted-history.lisp)
matches every observed record through the first reset or CLEAR, including
the record on the interrupting edge.

The [CLEAR and reply theorem](source-sampled-clear-reply-history.lisp) matches
the actual cancellation record and any finite released part of its reply.

The [STEP entry theorem](source-sampled-step-intake-frame.lisp) establishes the first arithmetic frame from the accepted request.

The [iterative-slot theorem](source-sampled-pre-head-complete-iterative-slot.lisp) matches all 128 clocks of a released root or division instruction. It derives the retiring tape and signed divider argument from the intake clocks.

The [interrupt theorem](source-sampled-pre-head-interruption.lisp) matches reset and CLEAR records during pre-head arithmetic and establishes the corresponding command-state relation.

The [normalization handoff](source-sampled-pre-head-logit-clear-entry.lisp) binds the saved PC 98 state to the first reference logit-clear clock and checks every normalized lane in the current physical and reference memories.

The [normalization cache invariant](reference-sampled-normalization-marked-shadow.lisp) tracks the addresses written by the current request and proves marked lanes agree with the fresh computation.

The [logit cache equivalence theorem](reference-sampled-logit-cached-equivalence.lisp) checks which RAM differences the head can read and proves equality of the complete score vector once all normalization lanes agree.

The [reference normalization history theorem](reference-sampled-remaining-prefix-history.lisp) recovers the actual normalized RAM by running the RMS prefix on the RAM at entry.

The [reached head theorem](source-sampled-reached-head-to-fresh-commit.lisp) relates the actual cached PC 98 state through every released head and sampler record to the fresh token commit. It uses the matching normalization prefix to identify the actual RAM.

The [head cache theorem](reference-sampled-reached-head-cache.lisp) shows the reference RAM after the released head agrees with the fresh cache for the requested tape away from head scratch addresses.

The [arithmetic retirement theorem](source-sampled-pre-head-retirement-successor.lisp) derives the next matched intake state or exact head-clear boundary.

The [fast-slot theorem](source-sampled-pre-head-complete-fast-slot-split.lisp) matches all eight released clocks, including the retiring write and its successor.

The [accepted STEP theorem](source-sampled-step-slot-entry.lisp) establishes the complete first arithmetic-slot invariant from the observed hardware and reference launch.

The [partial-slot theorem](source-sampled-pre-head-released-partial-slot.lisp) matches every released prefix shorter than a full instruction and reaches the corresponding intake or hold frame.

The [interrupted-slot theorem](source-sampled-pre-head-interrupted-slot.lisp) includes the actual reset or CLEAR clock and reaches the parked reset or reply relation.

The [cache transport theorem](source-sampled-pre-head-marked-cache-slot.lisp) tracks the actual reference plan, typed tape and scratch marks across slot retirement.

The [arithmetic history refinement](source-sampled-pre-head-history-to-boundary.lisp) covers arbitrary binary pin lists through a normalized head entry, exhaustion or an interrupting reset or CLEAR clock.
The [normalization history proof](source-sampled-pre-head-normalization-history.lisp) checks the reference control and memory schedule over the actual released arithmetic clocks.
The [head history refinement](source-sampled-head-history-to-boundary.lisp) matches the observed logit clear and MAC clocks up to the actual handoff to sampling or the first interruption.
The [sampler history refinement](source-sampled-sampler-to-boundary.lisp) carries the physical and reference states to the last CDF crossing or through a reset or CLEAR clock.
The [cache handoff](source-sampled-head-reusable-cache.lisp) carries the completed head’s physical cache and its fresh reference meaning into sampling.
The [source arithmetic-to-head theorem](source-sampled-arithmetic-to-head.lisp) connects the exact PC90 normalization history to the reached PC98 state, including the fresh normalized lanes and the actual UART cursor.
The [terminal sampler theorem](source-sampled-sampler-commit-to-reply.lisp) relates the observed commit, the token reply, and the physical and reference cache for the next request.
The [CLEAR handoff](source-sampled-clear-reusable-boundary.lisp) restores the empty reusable session after the measured CLEAR clock, including a reference wait word that normalizes to zero.
The [reply-history theorem](source-sampled-reusable-reply-history.lisp) relates every released reply clock and carries the reusable state to the next command or a reset.
The [reached head and sampled commit](source-sampled-head-sampler-complete.lisp) match the actual released clock history through the fresh seeded commit and establish the related reply and cache.
The [head and sampler handoff](source-sampled-compute-core-safety.lisp) preserves the parked core safety conditions that the next request uses.
The [APPEND successor theorem](source-sampled-reusable-append-successor.lisp) relates the physical tape write and UART acknowledgment and restores the reusable reply invariant.
The [interruption theorems](source-sampled-interruption-to-reusable.lisp) restore the reusable state after an actual reset or an accepted active CLEAR. The [idle CLEAR theorem](source-sampled-parked-clear-to-reply.lisp) covers every legal parked tape length, including 129.
The [STEP launch theorem](source-sampled-reusable-step-launch.lisp) identifies the clock that accepts STEP and establishes the actual arithmetic entry state.
The [head and sampler theorem](source-sampled-head-to-reusable-reply.lisp) derives the fresh sample and the reusable reply state after the terminal edge.
The [interruption boundary](source-sampled-interruption-history-boundary.lisp) handles the actual reset or CLEAR clock and establishes the service state from which the proof can check the succeeding pins.
The [finite-history induction](source-sampled-finite-history-induction.lisp) extends the clock match whenever every reusable state supplies a nonempty matched prefix and can resume on a nonempty suffix.
## Source observer and sampler completion

The [reset boundary](source-sampled-reset-boundary.lisp) establishes the
saved receiver, parser, tape, configured seed and live generator after an
asserted reset edge. It also establishes the idle transmitter, clears
operation ownership and matches the reference reset record.

The [released receiver proof](source-sampled-receiver-cycle.lisp) advances
the measured receiver with the reference on each released edge. The
[packet deadline proof](source-sampled-packet-deadline.lisp) needs exact
timer agreement only for a partial SETTINGS packet. The
[idle reply proof](source-idle-packet-reference-reply.lisp) derives the
completed packet's opcode width from the physical header.

The [commit record theorem](source-sampler-reference-commit-record.lisp)
matches the actual UART bit and the ordered CDF, sample commit and tape
write events on the terminal service edge. Its premises relate the
measured source state to the reference state. The
[fresh terminal selection theorem](source-sampler-fresh-terminal-selection.lisp)
derives the fresh token premise from the matching normalization entry and
the uninterrupted measured head and sampler history. The [accepted STEP theorem](source-sampled-step-request-prefix.lisp) handles
these conditions on actual accepted requests.

The [accepted APPEND successor proof](source-sampled-append-command-state.lisp)
maintains the saved service command relation when it appends a token. The
[APPEND record proof](source-sampled-append-record.lisp) ties that token to
the measured tape write and UART acknowledgment.
The [SETTINGS history invariant](source-sampled-settings-history-invariant.lisp)
ties the actual pending register to the reference UART prefix from reset
through receive and transmit clocks under the stated parser relations. The
[accepted SETTINGS record](source-sampled-settings-record.lisp) joins both
installed generator pairs, the ordered seed event and the version-two reply
on the checksum edge. The
[parked decoder theorem](source-sampled-quiet-decoder-record.lisp)
covers incomplete packets, rejected requests and timeouts from the matched
idle state. It proves the same UART output and absence of computation
events, using the matched deadline only for a partial SETTINGS packet.

The [transmitting state proof](source-sampled-transmitting-parked-state.lisp)
uses the saved parked core state and matched receiver and serializer. A released
transmitting clock preserves the parked state and the saved sampler registers
and matches the reference UART record and absence of computation events.

## Parser and tape lemmas

The [measured SETTINGS clock](source-settings-history.lisp) gives the
physical pending-seed capture or hold on each edge with defined parser
controls. The [SETTINGS checksum theorem](source-settings-command.lisp)
checks the accepted command at the measured checksum edge. With a defined
pending seed and generator inputs, the edge initializes both generator
pairs and requests the version-two reply. The
[physical payload history](source-settings-capture-run.lisp) proves that
sixteen defined measured captures fill the pending seed in reference
little-endian order. The [SETTINGS history and commit theorem](source-settings-commit-run.lisp)
connects this payload to both installed generator pairs on a subsequent
measured accepted checksum edge. The [scalar parser projection](source-parser-physical-prefix.lisp)
follows the six physical parser fields using the checked parser rules,
including when the pending seed is unknown. The [reference parser edge
theorem](source-parser-physical-reference.lisp) maintains the reference
partial packet and SETTINGS deadline on a released edge with the prescribed
parser widths, a matching prefix, no transmission in progress, and DONE low.
The parser prefix is independent of the winner value under these conditions.
The deadline comparison applies when the resulting partial packet is a
SETTINGS request. The [receiver byte theorem](source-parser-receiver-byte.lisp)
relates the measured byte and valid contacts to a defined reference-equivalent
UART receiver state. The [saved packet and tape counters](source-parser-and-counter-state.lisp)
proof checks both the state projection and initialization of all eight fields
on a sampled reset from arbitrary saved state.
The [command decoder theorem](source-packet-reference-commands.lisp) checks
that the byte-level parser cut and a complete reference frame select the
same observable command effects under the header and width conditions. A
reply kind and token are observable when the decoder requests transmission.
The [released decoder theorem](source-packet-from-receiver.lisp) connects
those effects to the byte and valid contact of the actual source receiver,
assuming the measured parser header matches the reference frame prefix.
The [SETTINGS payload theorem](source-settings-reference-byte.lisp) identifies
whether the same receiver edge contributes the next seed byte.
The [saved parser relation](source-parser-pin-transition.lisp) holds after
sampled reset and is preserved by a released nonterminal edge with matching
measured controls and a defined receiver state. The
[logical tape prefix](source-tape-prefix-refinement.lisp) starts with the
empty tape on arbitrary physical RAM. The measured nonterminal APPEND
updates the next physical slot and preserves this relation if the slot
matches the logical length. This follows from the
[source write-frame theorem](source-tape-append-clock.lisp).
The [tape counter edge theorem](source-service-tape-counters.lisp) checks
the measured length and cache count for reset, CLEAR, completion, and APPEND
under typed command inputs and an incoming length of at most 128. Completion increments the length and saves the old length as the cache count.
