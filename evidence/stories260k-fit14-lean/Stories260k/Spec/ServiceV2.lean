/-
  Exact Lean 4 counterpart of `evidence/stories260k-fit14/sources/service-v2.lisp`:
  observed edge record structure, read-sharing matcher `tpV2EffectsOk`, and
  all-history refinement predicate `tpV2Matches`.
-/

import Stories260k.Spec.Service

namespace Stories260k.Spec

/-- Observed record emitted on one rising clock edge:
    `(uart_tx_bit, observed_events)`.
    `uartTx = none` represents an unobserved (X/Z) serial output bit, which can
    never equal `some (tpTxPin ...)` — preserving ACL2's X-rejection guarantee. -/
structure EdgeRecord where
  uartTx : Option Bool
  events : List Event
  deriving DecidableEq, Repr, BEq

def tpV2ReadBatch : List Event → Bool
  | [] => true
  | .read _ _ _ :: rest => tpV2ReadBatch rest
  | _ :: _ => false

def tpV2MatchReads : List Event → List Event → List Event → Bool
  | [], observed, _ => observed.isEmpty
  | e :: expected, observed, seen =>
    match observed with
    | o :: obsRest =>
      if e == o then tpV2MatchReads expected obsRest (e :: seen)
      else seen.contains e && tpV2MatchReads expected observed seen
    | [] =>
      seen.contains e && tpV2MatchReads expected [] seen

def tpV2EffectsOk (expected observed : List Event) : Bool :=
  if tpV2ReadBatch expected then
    tpV2MatchReads expected observed []
  else
    expected == observed

/-- Exact Lean 4 counterpart of `tp-v2-matches`:
    On every rising edge:
    1. Observed serial output bit is binary and equals `tpTxPin next.tx`,
    2. Observed events satisfy `tpV2EffectsOk effects record.events`,
    3. Whenever the reference commits a token `(tape, ans)`, `ans = tpGreedy rom tape`. -/
def tpV2Matches : List (Bool × Bool) → List EdgeRecord → Nat → RomFn → ServiceState → Prop
  | [], records, _, _, _ => records = []
  | pins :: restPins, records, edge, rom, s =>
    let (next, effects, commit) := tpCycle pins edge rom s
    match records with
    | [] => False
    | rec :: restRecs =>
      rec.uartTx = some (tpTxPin next.tx) ∧
      tpV2EffectsOk effects rec.events = true ∧
      (match commit with
       | none => True
       | some (tape, ans) => ans = tpGreedy rom tape) ∧
      tpV2Matches restPins restRecs (edge + 1) rom next

theorem tpV2_no_idle_effects (observed : List Event) :
    tpV2EffectsOk [] observed = observed.isEmpty := by
  cases observed <;> rfl

theorem tpV2_mixed_and_non_read_effects_are_exact {expected observed : List Event}
    (h : tpV2ReadBatch expected = false) :
    tpV2EffectsOk expected observed = (expected == observed) := by
  simp [tpV2EffectsOk, h]

/-- Exact unit tests from `service-v2.lisp` lines 53-67 (all kernel-verified by `decide`). -/
theorem tpV2_service_v2_assertions :
    let ss := Event.read 17 (.scalar .ss) 0
    let x  := Event.read 17 (.idx1 .x 0) (-33)
    let expected := [ss, x, x]
    tpV2EffectsOk expected [ss, x] = true ∧
    tpV2EffectsOk expected [ss, x, x] = true ∧
    tpV2EffectsOk expected [ss] = false ∧
    tpV2EffectsOk expected [x, ss] = false ∧
    tpV2EffectsOk expected [ss, x, x, x] = false ∧
    tpV2EffectsOk expected [ss, .read 18 (.idx1 .x 0) (-33)] = false ∧
    tpV2EffectsOk expected [ss, .read 17 (.idx1 .x 1) (-33)] = false ∧
    tpV2EffectsOk expected [ss, .read 17 (.idx1 .x 0) (-32)] = false ∧
    tpV2EffectsOk [x, ss] [x, x] = false ∧
    tpV2EffectsOk [] [x] = false ∧
    tpV2EffectsOk [.issue 17 .mac [(some (.scalar .a), 0), (some (.idx1 .x 0), 0), (some (.idx1 .x 0), 0)] (.scalar .ss)]
                  [.issue 17 .mac [(some (.scalar .a), 0), (some (.idx1 .x 0), 0)] (.scalar .ss)] = false := by
  decide

end Stories260k.Spec
