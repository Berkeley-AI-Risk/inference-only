"""Replay the source-RTL proof books against the staged fit14 sources and trained model."""

import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import runpy
import shutil
import stat
import subprocess
import sys

HERE = Path(__file__).resolve().parent
PUBLIC_EVIDENCE_REVISION = "0fa777596b4a7e229dbf151c942508427eebb77b"
PUBLIC_EVIDENCE_TREE_SHA256 = "1646675da13453d3e30dd704369696253983634b5e8e44dca6d6cb615ad5e898"
SOURCE_MANIFEST_SHA256 = "c5a4317ded621a0ae2890e5cd618576f2315d12587a979a78b2c0f083f5e4f00"
SYSTEM_LOAD_COUNT = 1036
SYSTEM_LOAD_SHA256 = "9d426965c36d732a7d66d6a35f9273d1562b813a66c665bc99b28cadcf9d3ab0"
PREREQUISITES = (
    "program", "service", "service-v2", "square-slot", "board-pins", "rom-inputs",
    "service-io", "serial-output", "controller", "accesses", "operands",
    "scalar-banks", "addresses", "divider-edge", "service-mode", "tx-history", "engine-history",
    "cursor-refinement", "cursor-arguments", "root-history", "divider-history",
    "native-scratch-cold-plans",
)
MODEL_PREREQUISITES = (
    "stage-23/reference-fitted-scratch-reads",
    "stage-47/reference-fitted-scalar-widths",
    "stage-47/reached-product-source-widths",
    "stage-47/trained-logits",
    "stage-09/reference-fitted-rms-divisor",
    "stage-09/reference-fitted-attention-divisor",
    "stage-09/reference-fitted-swiglu-divisor",
)
THEOREMS = {
    "source-declarations": ("sv::stories260k-rtl-boundary-and-uart-initial-declarations",),
    "source-weight-read": (
        "sv::stories260k-rtl-synchronous-weight-port-selects-the-addressed-word",
        "sv::stories260k-rtl-enabled-weight-read-returns-the-initialized-array-entry",
    ),
    "source-startup": (
        "sv::stories260k-rtl-first-two-service-edges-sample-reset",
        "sv::stories260k-rtl-startup-pins-follow-two-sample-reset",
    ),
    "source-tx-startup": (
        "sv::stories260k-rtl-before-first-rise-with-static-reset",
        "sv::stories260k-rtl-reset-edge-establishes-idle-tx",
    ),
    "source-tape": (
        "sv::stories260k-rtl-tape-write-pins-follow-append-or-completion",
        "sv::stories260k-rtl-reset-or-clear-suppresses-core-done",
        "sv::stories260k-rtl-no-tape-write-on-reset-or-clear",
        "sv::stories260k-rtl-terminal-tape-write-retains-slot-128",
    ),
    "source-design": (
        "sv::stories260k-rtl-tape-primitive-mode-has-nine-data-and-eleven-address-bits",
    ),
    "source-tape-storage": (
        "sv::stories260k-rtl-tape-rising-edge-and-every-storage-bit",
        "sv::stories260k-rtl-tape-word-update-and-frame",
        "sv::stories260k-rtl-tape-read-only-on-first-live-fetch",
        "sv::stories260k-rtl-terminal-edge-stores-winner-in-slot-128-and-frames-other-words",
    ),
    "source-core-gates": (
        "sv::stories260k-rtl-core-work-gates-are-quiet-on-reset-cancel-idle-or-fault",
    ),
    "source-machine": (
        "sv::stories260k-rtl-service-has-only-pin-and-configuration-inputs",
        "sv::stories260k-rtl-service-samples-each-rising-edge",
    ),
    "source-rom": (
        "acl2::stories260k-rtl-initialization-files-contain-the-trained-model",
        "acl2::stories260k-rtl-rotary-instance-initializers-match-all-trained-words",
    ),
    "source-reset": (
        "sv::stories260k-rtl-complete-service-reset-edge-is-quiet-and-drives-idle-tx",
        "sv::stories260k-rtl-every-reset-edge-drives-idle-tx-and-suppresses-work",
    ),
    "source-configuration": (
        "sv::stories260k-rtl-source-static-memory-layout",
        "sv::stories260k-rtl-packs-all-initialized-source-words",
        "sv::stories260k-rtl-fixes-every-compiled-configuration-input",
        "sv::stories260k-rtl-configured-run-includes-compulsory-reset",
    ),
    "source-configured-edges": (
        "sv::stories260k-rtl-every-half-clock-uses-the-same-configured-model",
        "sv::stories260k-rtl-configured-service-is-quiet-on-every-reset",
        "sv::stories260k-rtl-board-reset-samples-are-quiet-on-the-qualified-history",
    ),
    "source-projection": (
        "sv::s260-four-state-list-equal-denotes",
        "sv::s260-projected-circuit-denotes",
    ),
    "source-tape-edges": (
        "sv::stories260k-rtl-tape-and-completion-equations-hold-on-the-service-edge",
        "sv::stories260k-rtl-tape-and-completion-equations-hold-on-every-service-edge",
        "sv::stories260k-rtl-decoded-commands-and-core-completion-determine-tape-pins",
    ),
    "source-reset-registers": (
        "sv::stories260k-rtl-reset-initializes-service-parser-uarts-and-core-cursor",
    ),
    "source-successor": (
        "sv::s260-projected-successor-denotes",
    ),
    "source-serial": (
        "sv::stories260k-rtl-serial-interface-is-the-uarts-parser-and-reply-machine",
        "sv::stories260k-rtl-serial-interface-holds-on-every-binary-pin-history",
    ),
    "source-controller": (
        "sv::stories260k-rtl-service-core-advances-the-lowered-instruction-cursor",
        "sv::stories260k-rtl-instruction-controls-and-next-cursor-follow-the-decoded-step",
    ),
    "source-register-carry": (
        "sv::stories260k-rtl-clock-carries-serial-and-cursor-registers-into-the-following-sample",
    ),
    "source-rx-history": (
        "sv::stories260k-rtl-uart-receiver-refines-the-reference-on-every-post-reset-pin-history",
    ),
    "source-decode": (
        "sv::stories260k-rtl-core-decodes-the-reference-instruction-and-loop-dimensions",
    ),
    "source-gate-edges": (
        "sv::stories260k-rtl-core-strobes-and-every-scalar-and-cache-primitive-enable",
    ),
    "source-scratch-memory": (
        "sv::stories260k-rtl-all-fourteen-scratch-memories-follow-their-observed-read-and-write-ports",
    ),
    "source-issue-operands": (
        "sv::stories260k-rtl-issue-arguments-select-each-reference-operand-in-order",
    ),
    "source-bank-access": (
        "sv::stories260k-rtl-read-and-write-strobes-follow-the-decoded-instruction-on-all-104-sites",
    ),
    "source-scratch-words": (
        "sv::stories260k-rtl-scratch-reads-the-old-word-and-writes-only-the-selected-word",
    ),
    "source-internal-ports": (
        "sv::stories260k-rtl-internal-probes-extend-both-samples-of-the-same-service-edge",
    ),
    "source-scalar-registers": (
        "sv::stories260k-rtl-nine-scalar-registers-store-results-and-capture-the-enabled-operands",
        "sv::stories260k-rtl-scalar-stores-update-only-the-decoded-destination",
    ),
    "source-checked-projection": (
        "sv::s260-lrat-svex-equality",
        "sv::s260-register-comparison-denotes",
    ),
    "source-address-buses": (
        "sv::s260-source-address-table-refines-every-reference-read-and-write-address",
        "sv::stories260k-rtl-physical-ram-and-rom-address-buses-implement-the-per-instruction-address-table",
    ),
    "source-reference-addresses": (
        "sv::stories260k-rtl-every-active-array-address-is-the-reference-operand-or-destination-address",
    ),
    "source-slow-engines": (
        "sv::stories260k-rtl-square-root-and-divider-follow-their-source-transition-on-every-service-edge",
    ),
    "source-arithmetic-recurrence": (
        "sv::stories260k-rtl-root-implements-the-numerical-recurrence-at-the-sampled-state",
        "sv::stories260k-rtl-divider-implements-the-numerical-recurrence-at-the-sampled-state",
    ),
    "source-observed-accesses": (),
    "source-observer": (
        "sv::stories260k-rtl-observer-recovers-all-104-operand-orders-and-write-destinations-from-source-muxes",
        "sv::stories260k-rtl-source-observer-retains-every-enabled-read-and-reports-every-issued-engine",
        "sv::stories260k-rtl-observer-produces-one-record-per-edge-including-initial-reset",
    ),
    "source-observer-reset": (
        "sv::stories260k-rtl-every-reset-edge-produces-exactly-the-v2-reset-record-and-clears-the-owner",
        "sv::stories260k-rtl-first-record-from-the-configured-source-is-the-compulsory-v2-reset",
    ),
    "source-v2-reset-history": (
        "sv::stories260k-rtl-every-all-reset-pin-history-satisfies-the-published-v2-relation",
    ),
    "source-fast-pipeline": (
        "sv::stories260k-rtl-fast-alu-multiplier-pipeline-and-result-mux-follow-the-source-equations",
        "sv::stories260k-rtl-trained-multiplier-returns-the-signed-w10-by-a16-product",
    ),
    "source-fast-values": (
        "sv::stories260k-rtl-fast-result-register-implements-the-reference-operations-on-issue",
        "sv::stories260k-rtl-active-fast-operation-needs-only-its-own-initialized-operands",
        "sv::s260-multiplier-operand-registers",
        "sv::stories260k-rtl-product-register-computes-the-selected-signed-product-at-age-three",
        "sv::stories260k-rtl-accumulation-adds-or-subtracts-the-latched-product-at-age-four",
        "sv::stories260k-rtl-writeback-selects-the-result-of-the-instruction-class",
    ),
    "source-cache-planes": (
        "sv::stories260k-rtl-all-64-configured-kv-bit-planes-update-on-the-actual-service-edge",
        "sv::stories260k-rtl-kv-memory-reads-the-old-cache-bit-and-preserves-every-other-address",
        "sv::stories260k-rtl-each-cache-primitive-receives-its-core-address-and-result-bit-and-drives-its-read-register",
    ),
    "source-idle-invariant": (
        "sv::s260-idle-invariant-after-reset", "sv::s260-idle-invariant-closed",
        "sv::s260-quiescent-rising-edge-samples",
    ),
    "source-v2-idle-history": (
        "sv::stories260k-rtl-every-post-reset-idle-line-history-satisfies-the-published-v2-relation",
    ),
    "source-transmit-history": (
        "sv::stories260k-rtl-every-transmitted-bit-follows-the-measured-response-sequence",
    ),
    "source-reference-transmitter": (
        "sv::stories260k-rtl-transmits-the-reference-uart-frames-for-admissible-measured-replies",
    ),
    "source-service-modes": (
        "sv::stories260k-rtl-service-mode-step-preserves-command-exclusion-and-tape-bounds",
    ),
    "source-record-pins": (
        "sv::stories260k-rtl-every-v2-record-carries-the-tx-pad-from-its-own-source-edge",
    ),
    "source-v2-refinement": (
        "sv::stories260k-rtl-post-reset-v2-reduces-to-physical-tx-and-ordered-effects",
    ),
    "source-command-history": (
        "sv::stories260k-rtl-parser-tracks-reference-packet-prefixes-and-decodes-clear",
    ),
    "source-rom-images": (
        "sv::s260-weight-image-at-logical-address",
        "sv::s260-rotary-and-exponential-logical-addresses",
    ),
    "source-trained-weight-port": (
        "sv::stories260k-rtl-source-weight-port-returns-the-trained-word-at-every-legal-address",
        "sv::stories260k-rtl-observed-weight-fetch-is-the-signed-model-coefficient",
    ),
    "source-exponential-port": (
        "sv::s260-source-exp-edge",
    ),
    "source-trained-exponential": (
        "sv::stories260k-rtl-exponential-port-returns-the-trained-entry-at-every-legal-index",
    ),
    "source-trained-rotary": (
        "sv::stories260k-rtl-rotary-port-returns-the-signed-trained-word-at-every-legal-address",
    ),
    "source-observed-rom-data": (
        "sv::stories260k-rtl-every-observed-rom-read-reports-the-addressed-reference-tensor-value",
    ),
    "source-command-dispatch": (
        "sv::stories260k-rtl-command-strobes-and-triggered-replies-follow-the-reference-packets",
    ),
    "source-parked-core": (
        "sv::s260-parked-after-reset",
        "sv::stories260k-rtl-before-start-only-clear-and-tape-write-can-produce-effects",
    ),
    "source-parked-tape": ("sv::s260-parked-table-result",),
    "source-parked-packet": ("sv::s260-parked-parser-port-properties",),
    "source-v2-command-prefix": (
        "sv::stories260k-rtl-every-command-history-before-an-accepted-step-satisfies-v2",
    ),
    "source-tape-readback": (
        "sv::stories260k-rtl-tape-preserves-every-other-word-and-returns-old-data-on-a-read",
    ),
    "source-tape-command-history": (
        "sv::stories260k-rtl-all-appended-tokens-remain-at-their-physical-addresses-before-first-step",
    ),
    "source-first-step-fetch": (
        "sv::stories260k-rtl-first-accepted-step-fetches-the-first-token-from-the-physical-tape",
    ),
    "source-running-schedule": (
        "sv::stories260k-rtl-running-clock-advances-the-reference-program-cursor-and-remaining-clock-count",
        "sv::stories260k-rtl-uninterrupted-compute-prefix-follows-the-reference-schedule",
    ),
    "source-step-schedule": (
        "sv::stories260k-rtl-first-accepted-step-installs-the-reference-plan-and-clock-count",
        "sv::stories260k-rtl-compute-clocks-after-the-first-step-follow-its-reference-plan",
    ),
    "source-v2-step-launch": (
        "sv::stories260k-rtl-command-history-through-the-first-accepted-step-satisfies-v2",
        "sv::stories260k-rtl-v2-after-the-first-accepted-step-continues-with-its-physical-owner",
    ),
    "source-clear-cancellation": (
        "sv::stories260k-rtl-clear-suppresses-every-model-and-tape-enable-and-stops-both-iterative-engines",
        "sv::stories260k-rtl-every-clear-emits-only-invalidate-and-releases-the-current-step-owner",
    ),
    "source-clear-recovery": (
        "sv::stories260k-rtl-clear-aborts-any-step-and-resumes-the-v2-command-protocol",
    ),
    "source-selected-unit": (
        "sv::stories260k-rtl-arithmetic-faults-are-excluded-by-the-selected-units-own-handshake",
        "sv::stories260k-rtl-each-running-clock-follows-the-schedule-with-only-the-selected-engine-conditions",
    ),
    "source-opening-clocks": (
        "sv::stories260k-rtl-first-1048-compute-clocks-follow-the-reference-schedule-for-arbitrary-rx",
    ),
    "source-observed-tape-word": (
        "sv::stories260k-rtl-observed-tape-read-is-the-addressed-pre-edge-ram-word",
        "sv::stories260k-rtl-first-compute-read-records-the-first-reference-token-at-slot-zero",
    ),
    "source-v2-first-read": (
        "sv::stories260k-rtl-first-compute-edge-emits-only-the-reference-tape-read",
        "sv::stories260k-rtl-command-history-through-the-first-compute-read-satisfies-v2",
    ),
    "source-slow-slot-history": (
        "sv::stories260k-rtl-measured-slow-slot-follows-the-unit-recurrence-on-every-prefix",
        "sv::stories260k-rtl-square-root-delivers-the-reference-result-and-retires-at-the-slot-boundary",
        "sv::stories260k-rtl-divider-delivers-reference-rounding-or-zero-divisor-fault-and-retires",
    ),
    "source-reset-rx-independence": (
        "sv::stories260k-rtl-first-reset-rx-cannot-change-any-v2-record",
    ),
    "source-board-v2": (
        "sv::stories260k-rtl-board-observer-starts-on-the-first-real-rise",
        "sv::stories260k-rtl-board-v2-on-any-history-reduces-to-its-post-reset-suffix",
        "sv::stories260k-rtl-raw-board-command-history-before-the-first-step-satisfies-v2",
        "sv::stories260k-rtl-raw-board-history-through-the-first-compute-read-satisfies-v2",
    ),
    "source-running-serial": (
        "sv::stories260k-rtl-running-parser-and-uart-follow-the-service-through-the-completion-reply",
        "sv::stories260k-rtl-first-accepted-step-enters-with-matched-serial-state",
        "sv::stories260k-rtl-running-uart-history-needs-only-the-core-completion-and-winner-interface",
    ),
    "source-copy-slot": (
        "sv::stories260k-rtl-copy-slot-routes-the-tape-word-to-issue-result-and-token-writeback",
        "sv::stories260k-rtl-first-copy-instruction-stores-the-first-appended-token-in-the-core",
    ),
    "source-v2-first-copy": (
        "sv::stories260k-rtl-the-first-copy-instruction-satisfies-v2-on-every-prefix",
        "sv::stories260k-rtl-raw-board-history-through-the-first-copy-instruction-satisfies-v2",
    ),
    "source-embedding-history": (
        "sv::stories260k-rtl-embedding-slots-select-the-token-index-and-trained-weight-at-their-issue-and-store-clocks",
        "sv::stories260k-rtl-the-first-step-stores-each-completed-embedding-coordinate-in-physical-scratch-memory",
        "sv::stories260k-rtl-all-64-physical-embedding-words-equal-the-trained-vector-at-clock-520",
    ),
    "source-v2-reset-recovery": (
        "sv::stories260k-rtl-v2-traces-compose-at-every-edge-with-the-measured-state-and-owner",
        "sv::stories260k-rtl-any-sampled-reset-restores-v2-through-the-next-command-prefix",
        "sv::stories260k-rtl-interrupting-any-computation-with-reset-preserves-the-prefix-verdict",
        "sv::stories260k-rtl-raw-board-reset-and-command-recovery-preserve-all-earlier-v2-obligations",
    ),
    "source-embedding-observation": (
        "sv::stories260k-rtl-embedding-instruction-observes-the-token-tensor-issue-and-write-on-their-own-clocks",
    ),
    "source-v2-embedding-slots": (
        "sv::stories260k-rtl-every-released-embedding-prefix-satisfies-v2-from-slot-entry",
    ),
    "source-v2-first-embedding": (
        "sv::stories260k-rtl-the-first-520-compute-clocks-satisfy-v2-on-every-input-prefix",
        "sv::stories260k-rtl-raw-board-first-step-through-all-64-embedding-writes-satisfies-v2",
    ),
    "source-product-slot-history": (
        "sv::stories260k-rtl-each-live-product-slot-enables-exactly-one-writeback-of-the-computed-reference-word",
    ),
    "source-normalization-wires": (
        "sv::stories260k-rtl-all-three-normalizations-select-the-square-and-bias-operands-and-update-sum-and-denominator",
    ),
    "source-first-normalization-history": (
        "sv::stories260k-rtl-first-step-reaches-square-root-with-the-exact-trained-embedding-sum-and-denominator",
    ),
    "source-normalization-monitor": (
        "sv::stories260k-rtl-only-the-selected-sum-and-scratch-reads-issue-and-destination-write-are-observed-during-normalization",
    ),
    "source-first-normalization-record": (
        "sv::stories260k-rtl-first-normalization-record-contains-the-model-values-and-the-single-shared-square-read",
    ),
    "source-running-model-alignment": (
        "sv::stories260k-rtl-on-any-fault-free-running-clock-the-measured-done-is-exactly-the-reference-commit",
        "sv::stories260k-rtl-after-the-first-step-every-done-bit-on-an-uninterrupted-fault-free-run-equals-the-model-commit-bit",
        "sv::stories260k-rtl-at-every-prefix-through-clock-1048-the-running-model-and-source-have-the-same-current-plan-index-and-age",
    ),
    "source-opening-model-storage": (
        "sv::stories260k-rtl-source-cursor-selects-the-live-model-effects-through-the-first-denominator-write",
    ),
    "source-v2-first-normalization": (
        "sv::stories260k-rtl-the-first-1048-compute-clocks-satisfy-v2-on-every-input-prefix",
        "sv::stories260k-rtl-raw-board-first-step-through-the-first-denominator-write-satisfies-v2",
    ),
    "source-running-instruction-strobes": (
        "sv::stories260k-rtl-all-104-source-sites-select-the-current-model-transaction-and-drive-its-opcode",
        "sv::stories260k-rtl-on-the-entire-fault-free-first-run-the-opcode-issue-store-and-bank-strobe-streams-equal-the-running-model",
    ),
    "source-running-address-trace": (
        "sv::stories260k-rtl-the-physical-array-write-address-is-the-destination-of-the-running-reference-transaction",
        "sv::stories260k-rtl-every-direct-array-read-port-addresses-the-operand-of-the-running-reference-transaction",
        "sv::stories260k-rtl-the-indexed-rom-pin-uses-the-running-model-address-once-the-selected-operand-arrives",
        "sv::stories260k-rtl-on-every-clock-of-the-first-fault-free-run-the-physical-address-pins-select-the-running-model-reads-and-writes",
    ),
    "source-running-scratch-ports": (
        "sv::stories260k-rtl-on-a-running-clock-the-fourteen-ordinary-arrays-read-and-update-the-words-selected-by-the-reference-transaction",
    ),
    "source-running-scratch-history": (
        "sv::stories260k-rtl-after-the-first-step-agreement-of-any-ordinary-scratch-word-is-determined-by-its-last-physical-store",
    ),
    "source-scratch-defined-before-read": (
        "sv::stories260k-rtl-after-the-first-accepted-step-every-ordinary-scratch-operand-has-an-earlier-physical-store-to-the-same-word",
        "sv::stories260k-rtl-every-ordinary-fetch-after-first-step-returns-reference-operand-bits-exactly-when-its-latest-stored-result-matched",
    ),
    "source-slow-unit-startup": (
        "sv::stories260k-rtl-both-arithmetic-units-start-the-first-square-root-with-reset-contents",
    ),
    "source-root-slot-wires": (
        "sv::stories260k-rtl-every-square-root-site-fetches-the-denominator-drives-the-radicand-and-stores-the-unit-response",
    ),
    "source-first-root-history": (
        "sv::stories260k-rtl-the-first-square-root-of-the-trained-denominator-completes-and-is-written-back-at-clock-1176",
    ),
    "source-root-observer": (
        "sv::stories260k-rtl-the-first-root-slot-observes-one-denominator-fetch-one-engine-launch-and-one-result-write",
    ),
    "source-v2-first-root": (
        "sv::stories260k-rtl-the-first-1176-compute-clocks-satisfy-v2-on-every-input-prefix",
        "sv::stories260k-rtl-raw-board-first-step-through-the-first-square-root-writeback-satisfies-v2",
    ),
    "source-running-scalar-ports": (
        "sv::stories260k-rtl-each-of-the-nine-running-scalars-captures-the-selected-operand-and-stores-only-its-reference-directed-result",
    ),
    "source-running-scalar-history": (
        "sv::stories260k-rtl-after-the-first-step-each-scalar-agrees-with-the-reference-bits-exactly-as-determined-by-its-latest-store",
    ),
    "source-scalar-defined-before-read": (
        "sv::stories260k-rtl-every-named-scalar-fetch-after-first-step-has-a-preceding-store-and-returns-its-latest-result-bits",
    ),
    "source-running-scalar-values": (
        "sv::stories260k-rtl-all-reached-scalar-reads-and-writes-fit-the-source-registers-exactly",
        "sv::stories260k-rtl-a-matching-latest-scalar-store-delivers-the-exact-signed-operand-at-the-observer",
    ),
    "source-running-slow-operand-ranges": (
        "sv::stories260k-rtl-every-running-square-root-argument-fits-45-bits-and-every-reference-divisor-is-positive-and-fits-64-bits",
    ),
    "source-running-divider-inputs": (
        "sv::stories260k-rtl-the-divider-request-port-selects-the-actual-scalar-attention-word-or-positive-literal-at-every-division-site",
        "sv::stories260k-rtl-all-twelve-literal-divider-sites-drive-the-positive-reference-denominator-on-the-actual-request-bus",
    ),
    "source-divider-intake": (
        "sv::s260-variable-divisor-delivery-from-fetch-to-issue",
    ),
    "source-running-divisor-delivery": (
        "sv::stories260k-rtl-each-variable-divisor-fetch-reads-the-word-supplied-by-its-latest-physical-store",
        "sv::stories260k-rtl-the-live-cursor-after-the-first-step-identifies-the-transaction-in-the-trained-computation",
        "sv::stories260k-rtl-the-five-variable-divider-sites-drive-the-exact-positive-denominator-when-the-last-physical-store-delivered-the-reference-bits",
    ),
    "source-stored-operand-inputs": (
        "sv::s260-fetched-scalar-or-scratch-word-is-still-on-the-input-at-issue",
        "sv::s260-a-stored-argument-of-any-instruction-is-wired-to-the-bus-at-its-own-position",
    ),
    "source-stored-operand-delivery": (
        "sv::stories260k-rtl-every-stored-scalar-or-scratch-argument-reaches-its-own-issue-bus-when-its-latest-write-matches",
    ),
    "source-model-dividend-widths": (
        "acl2::s260-the-numerator-before-every-trained-projection-division-fits-signed33",
        "acl2::s260-the-numerator-before-attention-division-fits-signed56",
    ),
    "source-running-slow-request-data": (
        "sv::stories260k-rtl-the-square-root-request-pin-carries-the-low-45-bits-of-the-first-arithmetic-argument",
        "sv::stories260k-rtl-every-reached-divider-numerator-and-root-radicand-arrives-at-the-unit-when-its-most-recent-write-matches",
    ),
    "source-retired-slow-requests": (
        "sv::stories260k-rtl-all-twenty-iterative-sites-drive-exact-reference-operands-after-the-earlier-instructions-retire-correctly",
        "sv::stories260k-rtl-on-the-running-iterative-instruction-the-unit-requests-and-register-transition-follow-the-slot-recurrence",
        "sv::stories260k-rtl-the-iterative-unit-sees-request-valid-and-reference-data-and-takes-its-issue-transition-after-correct-earlier-retirements",
    ),
    "source-iterative-response-wires": (
        "sv::s260-issue-and-store-are-timed-independently-of-the-unit-responses",
        "sv::stories260k-rtl-a-selected-divider-or-root-response-drives-the-writeback-bus-even-with-unknowns-on-the-other-inputs",
    ),
    "source-iterative-clock-writeback": (
        "sv::stories260k-rtl-a-scheduled-iterative-clock-is-fault-free-and-writes-the-reference-answer-on-the-last-edge",
    ),
    "source-iterative-slot-trace": (
        "sv::s260-iterative-slot-trace-preserves-the-controller-retirements-and-arithmetic-state",
        "sv::s260-every-slow-transaction-reached-on-the-trained-first-run-is-valid-for-the-unit",
    ),
    "source-reached-iterative-slots": (
        "sv::stories260k-rtl-every-prefix-of-a-reached-divider-or-square-root-slot-is-fault-free-and-the-complete-slot-retires-the-reference-result-from-typed-idle",
    ),
    "source-inactive-iterative-unit": (
        "sv::s260-every-clock-of-another-instruction-preserves-the-unselected-idle-unit",
    ),
    "source-reached-iterative-entry": (
        "sv::stories260k-rtl-both-iterative-units-are-typed-idle-at-every-first-run-instruction-entry-after-correct-preceding-retirements",
        "sv::stories260k-rtl-each-reached-divider-or-square-root-slot-establishes-its-own-handshakes-fault-exclusion-and-reference-writeback",
    ),
    "source-running-immediate-arguments": (
        "sv::stories260k-rtl-each-literal-and-loop-index-argument-is-the-encoded-reference-operand-on-its-own-bus",
    ),
    "source-reached-argument-delivery": (
        "sv::s260-fetch-and-wait-exclude-faults-at-every-reached-instruction",
        "sv::stories260k-rtl-every-scalar-and-scratch-argument-reaches-the-issue-bus-with-its-reference-storage-bits-after-correct-retirements",
    ),
    "source-short-arithmetic-wires": (
        "sv::s260-measured-multiply-mode-follows-the-instruction",
        "sv::s260-real-fast-issue-installs-the-selected-operands-result",
        "sv::s260-fast-writeback-selects-the-saved-register",
    ),
    "source-short-instruction-slots": (
        "sv::stories260k-rtl-all-eight-clock-instructions-except-exponential-lookup-run-to-retirement-without-an-arithmetic-fault",
        "sv::stories260k-rtl-a-fast-instruction-needs-only-the-selected-operands-and-lookup-status-on-clock-three-to-retire-the-reference-result",
    ),
    "source-fast-operand-delivery": (
        "sv::s260-any-reached-immediate-scalar-or-in-range-scratch-value-is-the-signed-integer-on-its-selected-issue-bus",
        "sv::s260-every-fast-operand-from-an-immediate-scalar-or-in-range-scratch-word-is-correct-on-the-single-issue-clock",
    ),
    "source-reached-fast-instructions": (
        "sv::s260-a-reached-ordinary-fast-instruction-retires-correctly-when-its-scratch-operands-fit",
        "sv::stories260k-rtl-all-thirty-four-scalar-and-immediate-fast-instructions-run-fault-free-and-retire-their-reference-result-after-correct-earlier-retirements",
        "sv::s260-the-fixed-program-has-thirty-four-scalar-and-immediate-fast-sites",
    ),
    "source-reached-attention-difference": (
        "sv::s260-the-reached-attention-difference-satisfies-the-fast-input-domain",
        "sv::stories260k-rtl-the-reached-attention-score-difference-reads-both-scratch-words-and-retires-the-reference-result",
    ),
    "source-model-cache-copy-widths": (
        "acl2::s260-every-reached-cache-copy-reads-a-signed-16-bit-model-source",
    ),
    "source-reached-cache-copy": (
        "sv::s260-cache-copy-at-the-reached-coordinate-satisfies-the-fast-operand-domain",
        "sv::stories260k-rtl-the-reached-key-and-value-cache-copy-instructions-retire-the-trained-source-word",
    ),
    "source-model-winner-logit-widths": (
        "acl2::s260-the-head-seed-and-winner-scan-read-a-signed-forty-bit-trained-logit",
    ),
    "source-reached-winner-scan": (
        "sv::s260-the-head-instruction-at-the-reached-coordinate-satisfies-the-fast-operand-domain",
        "sv::stories260k-rtl-the-reached-best-seed-winner-and-maximum-instructions-retire-their-trained-reference-results",
    ),
    "source-model-residual-inputs": (
        "acl2::s260-a-reached-residual-add-reads-two-signed-sixteen-bit-coordinates",
    ),
    "source-model-swiglu-inputs": (
        "acl2::s260-a-reached-swiglu-row-reads-signed-sixteen-bit-gate-and-up-coordinates",
    ),
    "source-reached-residual-and-gate": (
        "sv::s260-the-four-reached-residual-or-gate-sites-satisfy-the-fast-operand-domain",
        "sv::stories260k-rtl-the-reached-residual-add-gate-magnitude-and-sign-selection-retire-their-reference-results",
    ),
    "source-model-attention-maximum": (
        "acl2::s260-partial-head-maximum-fits-its-48-bit-bank-throughout-rescaling",
        "acl2::s260-a-reached-head-maximum-instruction-reads-its-two-signed-source-words",
        "acl2::s260-a-reached-score-rescale-multiply-reads-the-original-signed-forty-bit-dot",
    ),
    "source-reached-attention-maximum": (
        "sv::stories260k-rtl-the-reached-head-maximum-reads-the-prior-maximum-and-score-and-retires-the-reference-result",
    ),
    "source-running-product-controls": (
        "sv::s260-the-reached-transaction-identifies-the-source-product-lane",
        "sv::s260-the-multiplier-gets-its-real-opcode-age-issue-and-lane-every-running-clock",
    ),
    "source-running-product-slots": (
        "sv::s260-product-clock-uses-the-measured-registers-and-retires-the-original-transaction",
        "sv::stories260k-rtl-a-reached-product-needs-only-its-selected-multiplicands-and-accumulator-on-clock-three",
    ),
    "source-stored-product-slots": (
        "sv::s260-a-product-with-ordinary-sources-receives-its-reference-words-on-the-issue-clock",
        "sv::s260-a-reached-product-with-ordinary-sources-retires-correctly-when-its-inputs-fit",
    ),
    "source-reached-normalization-gate-products": (
        "sv::s260-every-reached-scalar-or-gate-product-fits-its-source-inputs",
        "sv::stories260k-rtl-nine-reached-normalization-and-gate-products-retire-the-reference-result-after-correct-earlier-retirements",
    ),
    "source-reached-score-product": (
        "sv::s260-the-reached-score-product-fits-its-multiplier-and-operand-buses",
        "sv::stories260k-rtl-the-reached-attention-rescale-multiplies-the-reference-score-and-retires-its-result",
    ),
    "source-model-head-probability-sum": (
        "acl2::s260-the-current-head-sum-fits-its-bank-at-each-probability-row",
        "acl2::s260-the-reached-head-sum-add-reads-the-partial-sum-and-its-trained-probability",
    ),
    "source-reached-head-probability-sum": (
        "sv::stories260k-rtl-the-reached-attention-sum-reads-the-running-total-and-trained-probability-and-retires-the-reference-result",
    ),
    "source-trained-weight-operands": (
        "sv::s260-a-weight-key-has-the-checked-released-coefficient",
        "sv::s260-a-reached-weight-read-selects-the-model-flat-address-and-holds-after-fetch",
    ),
    "source-reached-trained-weight-operands": (
        "sv::s260-a-running-explicit-weight-is-fetched-held-and-sign-extended-at-its-reference-position",
        "sv::stories260k-rtl-every-reached-explicit-weight-product-receives-its-trained-operand-on-clock-three",
    ),
    "source-model-projection-prefix": (
        "acl2::s260-a-partial-trained-projection-has-a-signed40-accumulator-and-a16-activation",
        "acl2::s260-the-live-projection-reads-its-actual-signed40-and-a16-words",
    ),
    "source-reached-projection-products": (
        "sv::s260-a-reached-trained-product-retires-correctly-when-its-other-operands-fit",
        "sv::stories260k-rtl-the-seven-reached-layer-projection-macs-retire-the-trained-reference-result",
    ),
    "source-model-rms-gain-operands": (
        "acl2::s260-a-reached-rms-gain-multiply-reads-a16-and-trained10",
    ),
    "source-reached-rms-gain-products": (
        "sv::stories260k-rtl-the-three-reached-rms-gain-multiplies-retire-the-trained-reference-result",
    ),
    "source-model-tied-logit-product": (
        "acl2::s260-the-reached-logit-mac-reads-signed40-and-signed16",
    ),
    "source-reached-tied-logit-product": (
        "sv::stories260k-rtl-the-reached-tied-logit-mac-retires-the-trained-reference-result",
    ),
    "source-rotary-operand-register": (
        "sv::stories260k-rtl-the-trained-rotary-word-reaches-both-coefficient-inputs-after-one-idle-edge",
        "sv::s260-source-rotary-enable-follows-the-running-site-and-age",
        "sv::s260-the-rotary-instruction-selects-its-cosine-or-sine-address",
        "sv::s260-the-rotary-table-word-is-its-reference-signed16-value",
    ),
    "source-reached-rotary-operands": (
        "sv::s260-rotary-fetch-and-wait-are-the-first-two-aligned-source-clocks",
        "sv::s260-the-live-rotary-selector-requests-the-transaction-coefficient",
        "sv::stories260k-rtl-all-eight-rotary-products-receive-the-reference-coefficient-on-clock-three",
    ),
    "source-model-rotary-product-inputs": (
        "acl2::s260-reached-rotary-product-has-a16-pair-and-signed32-running-product",
        "sv::s260-live-rotary-product-inputs-have-the-storage-and-multiplier-widths",
    ),
    "source-reached-rotary-products": (
        "sv::stories260k-rtl-the-eight-reached-rotary-products-retire-the-trained-reference-result",
    ),
    "source-reached-rms-square-products": (
        "acl2::s260-all-square-sites-keep-the-trained-a16-input-and-a48-accumulator",
        "sv::s260-the-live-square-accumulation-satisfies-the-stored-product-domain",
        "sv::stories260k-rtl-the-three-reached-rms-square-accumulations-retire-the-trained-reference-result",
    ),
    "source-cache-operand-assembly": (
        "sv::s260-cache-half-selection-follows-the-source-fetch-enable",
        "sv::s260-cache-output-and-select-registers-carry-to-the-next-low-sample",
        "sv::s260-the-binary-cache-selector-chooses-the-assembled-source-word",
        "sv::stories260k-rtl-the-selected-cache-operand-equals-the-observed-plane-word",
        "sv::stories260k-rtl-cache-memory-and-operand-register-samples-carry-across-the-clock",
    ),
    "source-cache-plane-ports": (
        "sv::stories260k-rtl-the-cache-selector-captures-the-fetch-half-and-holds-without-a-fetch",
        "sv::stories260k-rtl-each-cache-plane-is-enabled-only-for-its-bank-and-half",
    ),
    "source-cache-plane-state": (
        "sv::s260-named-plane-of-either-cache-half-is-checked",
        "sv::stories260k-rtl-the-cache-half-selector-advances-to-the-next-released-sample",
        "sv::stories260k-rtl-configured-cache-plane-state-advances-to-the-next-released-sample",
    ),
    "source-cache-store-history": (
        "sv::stories260k-rtl-the-last-physical-store-determines-a-cache-plane-bit",
    ),
    "source-running-cache-ports": (
        "sv::s260-only-four-source-sites-access-the-key-value-cache",
        "sv::stories260k-rtl-cache-requests-and-addresses-follow-the-running-reference-transaction",
        "sv::stories260k-rtl-running-reference-keeps-the-cache-plane-controls-in-range",
    ),
    "source-running-cache-storage": (
        "sv::stories260k-rtl-only-the-reached-reference-store-can-change-the-addressed-cache-bit",
        "sv::stories260k-rtl-a-correct-retirement-makes-the-written-cache-bit-match-the-reference",
        "sv::stories260k-rtl-correct-retirements-preserve-cache-bits-and-establish-agreement-at-every-written-key",
    ),
    "source-cache-fetch-issue": (
        "sv::stories260k-rtl-a-qualified-cache-fetch-returns-the-selected-stored-bit-on-the-next-clock",
        "sv::stories260k-rtl-the-cache-read-output-holds-through-an-edge-without-a-fetch",
        "sv::stories260k-rtl-fetching-a-correctly-retired-cache-key-supplies-the-reference-operand-word",
    ),
    "source-attention-cache-operand": (
        "sv::s260-a-reached-cache-fetch-and-wait-follow-the-reference",
        "sv::stories260k-rtl-the-two-attention-products-sign-extend-their-cache-word-onto-argument-two",
        "sv::stories260k-rtl-the-attention-cache-argument-is-the-signed-reference-word-after-a-correct-store",
        "sv::s260-live-source-attention-products-select-the-resolved-cache-key",
    ),
    "source-reference-cache-schedule": (
        "sv::s260-every-cache-copy-block-contains-a-store-to-each-of-its-keys",
        "sv::s260-scheduled-cache-key-is-written-when-its-store-leaves-the-plan",
        "sv::s260-the-first-reference-plan-schedules-every-cache-key-in-the-tape",
        "sv::s260-the-remaining-attention-plan-has-no-store-to-the-cache-key-it-reads",
    ),
    "source-first-step-cache-reads": (
        "sv::s260-the-attention-cache-store-has-retired-when-the-first-plan-reaches-the-read",
        "sv::stories260k-rtl-every-first-step-attention-read-has-an-earlier-store-to-its-cache-key",
    ),
    "source-model-attention-cache-widths": (
        "acl2::s260-cache-word-retains-the-ingested-value-through-both-attention-read-prefixes",
        "sv::s260-all-model-attention-cache-arguments-are-signed16-on-the-legal-source-coordinates",
    ),
    "source-first-step-attention-cache-argument": (
        "sv::stories260k-rtl-first-step-attention-products-take-the-reference-cache-word-at-issue",
    ),
    "source-model-attention-score-widths": (
        "acl2::s260-a-reached-score-product-has-a-signed16-query-and-signed40-partial-score",
    ),
    "source-reached-attention-products": (
        "sv::s260-an-attention-product-with-in-range-scratch-inputs-receives-its-reference-words",
        "sv::s260-a-reached-attention-product-retires-correctly-when-its-other-operands-fit",
    ),
    "source-reached-attention-score-product": (
        "sv::stories260k-rtl-the-reached-attention-score-product-retires-the-trained-reference-result",
    ),
    "source-model-attention-value-widths": (
        "acl2::s260-earlier-value-heads-times-and-lanes-frame-the-current-accumulator-and-probability",
        "acl2::s260-weighted-value-product-at-each-site-draws-from-its-trained-prefix",
    ),
    "source-reached-attention-value-product": (
        "sv::stories260k-rtl-the-reached-attention-value-product-retires-the-trained-reference-result",
    ),
    "source-exponential-clamp": (
        "sv::s260-the-low-exponential-contacts-match-the-core-pins",
        "sv::stories260k-rtl-the-exponential-request-index-clamps-the-signed-sampled-argument",
    ),
    "source-reached-exponential-operands": (
        "sv::s260-first-step-exponential-sites-supply-the-signed-reference-scalar-on-clock-two",
        "sv::stories260k-rtl-both-reached-exponential-lookups-request-the-clamped-reference-index",
    ),
    "source-exponential-transactions": (
        "sv::s260-exponential-lookup-requests-fire-only-at-age-one",
        "sv::stories260k-rtl-the-exponential-response-and-state-reach-the-next-released-sample",
        "sv::stories260k-rtl-a-released-exponential-request-delivers-the-reference-value-to-the-core-next-clock",
    ),
    "source-reached-exponential-response": (
        "sv::stories260k-rtl-both-first-step-lookup-sites-supply-the-trained-response-at-issue",
    ),
    "source-reached-exponential-retirement": (
        "sv::stories260k-rtl-both-first-step-lookups-retire-correctly-when-the-range-flag-is-clear",
    ),
    "source-exponential-range-equations": (
        "sv::s260-the-extracted-exponential-range-expression-uses-the-two-error-conditions",
    ),
    "source-exponential-range-invariant": (
        "sv::stories260k-rtl-exponential-reset-or-clear-establishes-the-safe-sample",
        "sv::stories260k-rtl-exponential-legal-released-requests-preserve-the-safe-sample",
        "sv::stories260k-rtl-the-safe-exponential-sample-carries-to-the-next-released-edge",
    ),
    "source-exponential-before-launch": (
        "sv::stories260k-rtl-the-exponential-block-is-quiet-through-the-first-launch",
    ),
    "source-exponential-running-request": (
        "sv::stories260k-rtl-the-running-exponential-request-is-exactly-the-age-one-lookup",
        "sv::s260-a-safe-exponential-sample-clears-the-controller-range-input",
        "sv::stories260k-rtl-a-permitted-running-edge-preserves-exponential-safety",
    ),
    "source-first-step-exponential-range": (
        "sv::s260-every-reached-first-step-request-receives-a-known-clamp-operand",
        "sv::stories260k-rtl-first-step-correct-retirements-preserve-exponential-safety-through-every-permitted-prefix",
    ),
    "source-first-step-exponential-retirement": (
        "sv::stories260k-rtl-both-reached-first-step-lookups-retire-correctly",
    ),
    "source-running-tape-contents": (
        "sv::stories260k-rtl-every-occupied-tape-word-matches-the-model-through-the-nonterminal-first-step",
        "sv::s260-the-reference-tape-through-first-step-contains-nine-bit-tokens",
    ),
    "source-reached-token-copy": (
        "sv::stories260k-rtl-a-reached-token-copy-retires-correctly-at-every-first-step-position",
    ),
    "source-reached-embedding": (
        "sv::stories260k-rtl-a-reached-embedding-retires-the-trained-coefficient-at-every-first-step-position",
    ),
    "source-first-step-slot-retirement": (
        "sv::s260-all-104-first-step-sites-have-a-slot-retirement-proof",
        "sv::stories260k-rtl-every-reached-first-step-instruction-prefix-executes-with-correct-retirement",
    ),
    "source-first-step-arithmetic": (
        "sv::stories260k-rtl-an-uninterrupted-first-step-retires-every-reference-result-and-matches-commit-timing",
    ),
    "source-first-step-winner": (
        "sv::stories260k-rtl-on-an-uninterrupted-first-step-the-physical-winner-equals-the-reference-commit-token",
    ),
    "source-first-step-uart": (
        "sv::stories260k-rtl-the-uart-trace-through-uninterrupted-first-step-completion-matches-the-reference",
    ),
    "source-first-step-clear-trace": (
        "sv::stories260k-rtl-first-step-retirements-uart-and-clear-follow-the-reference-from-external-inputs",
    ),
    "source-first-step-reply": (
        "sv::stories260k-rtl-the-entire-uart-reply-after-uninterrupted-first-step-completion-matches-the-reference",
    ),
    "source-first-step-commit-tape": (
        "sv::stories260k-rtl-length-and-cache-counts-match-the-reference-through-uninterrupted-first-step-completion",
        "sv::stories260k-rtl-the-uninterrupted-first-step-commit-appends-the-reference-token-and-preserves-the-tape",
    ),
    "source-first-step-clear-recovery": (
        "sv::stories260k-rtl-a-clear-interrupting-the-first-step-recovers-the-v2-trace-through-the-next-command-prefix",
    ),
    "source-first-step-reply-effects": (
        "sv::stories260k-rtl-every-released-record-of-the-first-step-completion-reply-satisfies-v2",
    ),
    "source-first-step-commit-effects": (
        "sv::stories260k-rtl-the-first-step-commit-ends-with-the-reference-winner-read-and-tape-write",
    ),
    "source-first-step-commit-record": (
        "sv::stories260k-rtl-the-first-step-commit-record-matches-the-reference-in-full",
        "sv::stories260k-rtl-the-first-step-commit-clock-satisfies-v2-and-commits-a-fresh-greedy-token",
    ),
    "source-first-step-commit-cache": (
        "sv::stories260k-rtl-the-first-step-commits-every-key-and-value-cache-bit-for-the-cached-prefix",
    ),
    "source-first-step-reply-cache": (
        "sv::stories260k-rtl-every-released-prefix-of-the-first-step-reply-preserves-the-committed-cache-relation",
    ),
    "source-command-continuation": (
        "sv::stories260k-rtl-the-command-history-after-the-first-commit-satisfies-v2-until-the-next-step",
    ),
    "source-command-cache": (
        "sv::stories260k-rtl-the-post-commit-command-prefix-preserves-every-valid-cache-bit",
    ),
    "source-next-step-launch": (
        "sv::stories260k-rtl-the-next-accepted-step-starts-at-the-first-uncached-token",
    ),
    "source-next-step-fetch": (
        "sv::stories260k-rtl-the-next-accepted-step-fetches-the-first-uncached-token",
    ),
    "source-running-middle-records": (
        "sv::stories260k-rtl-the-first-step-middle-clock-record-matches-the-reference",
        "sv::stories260k-rtl-every-interior-first-step-compute-clock-record-matches-the-reference",
    ),
    "source-running-retirement-records": (
        "sv::stories260k-rtl-first-step-nonterminal-writeback-record-matches-v2-at-its-destination-width",
    ),
    "source-first-step-writeback-ranges": (
        "sv::stories260k-rtl-first-step-nonterminal-scalar-and-cache-writebacks-satisfy-v2",
        "sv::stories260k-rtl-first-step-scalar-cache-constant-and-saturated-writebacks-satisfy-v2",
        "sv::s260-first-step-writeback-ranges-by-source-site",
    ),
    "source-first-step-complete-writebacks": (
        "sv::s260-scratch-catalog-agrees-with-source-ports",
        "sv::s260-a-reached-reference-scratch-operand-fits-the-source-read-port",
        "sv::stories260k-rtl-every-first-step-nonterminal-writeback-record-satisfies-v2",
    ),
    "source-first-step-stored-payloads": (
        "sv::s260-every-indexed-scratch-operand-at-an-aligned-source-state-fits",
        "sv::stories260k-rtl-first-step-stored-fetch-payloads-equal-the-reference-integers",
        "sv::stories260k-rtl-first-step-stored-issue-payloads-equal-the-reference-integers",
    ),
    "source-fetch-observer-order": (
        "sv::s260-source-read-roles-follow-the-exact-program-instruction",
        "sv::s260-observer-orders-read-rows-by-first-use",
        "sv::s260-aligned-fetch-has-no-nonread-effects-in-either-machine",
        "sv::stories260k-rtl-aligned-fetch-records-satisfy-v2-when-source-read-rows-match",
    ),
    "source-first-step-ordinary-read-rows": (
        "sv::s260-same-bank-operands-of-a-fixed-source-instruction-use-the-same-template",
        "sv::s260-an-aligned-ordinary-read-row-has-the-reference-address",
        "sv::s260-first-step-ordinary-fetch-row-equals-its-reference-word",
    ),
    "source-first-step-local-read-rows": (
        "sv::s260-all-nine-scalar-fetch-control-nets-fan-out-to-the-observer-planes",
        "sv::s260-first-step-scalar-fetch-row-equals-its-reference-word",
        "sv::s260-first-step-local-read-rows-equal-the-reference-local-reads",
    ),
    "source-first-step-tape-read-rows": (
        "sv::s260-tape-read-observer-gate-follows-the-aligned-copy-site",
        "sv::s260-an-aligned-tape-row-observes-the-reference-tape",
        "sv::stories260k-rtl-first-step-tape-observations-match-the-reference-transaction",
    ),
    "source-next-step-ready": (
        "sv::s260-typed-iterative-units-stay-idle-through-command-traffic",
        "sv::s260-next-step-obtains-a-ready-slot-after-the-first-command-suffix",
    ),
    "source-cached-step-cache-reads": (
        "sv::s260-the-new-attention-cache-store-has-retired-when-a-cached-plan-reads-it",
        "sv::s260-matched-cached-plan-has-the-correct-bit-for-every-attention-cache-fetch",
        "sv::stories260k-rtl-every-valid-cache-bit-matches-at-the-next-accepted-launch",
    ),
    "source-cached-step-operands": (
        "sv::s260-an-accepted-cached-launch-establishes-cold-scratch-and-tape-extent",
        "sv::s260-command-history-preserves-the-entire-cached-prefix",
        "sv::stories260k-rtl-the-next-accepted-step-establishes-the-cached-operand-invariants",
        "sv::stories260k-rtl-a-cached-step-issues-scalar-and-scratch-operands-from-their-correct-stores",
        "sv::stories260k-rtl-a-cached-step-from-the-pins-issues-the-reference-attention-word",
    ),
    "source-cached-step-local-arithmetic": (
        "sv::s260-the-token-copy-is-the-only-ordinary-alu-site-with-a-nonlocal-read",
        "sv::stories260k-rtl-every-cached-alu-slot-with-local-operands-retires-correctly",
        "sv::stories260k-rtl-the-thirteen-cached-products-with-local-operands-retire-correctly",
        "sv::stories260k-rtl-both-cached-attention-products-retire-their-reference-results",
    ),
    "source-cached-step-tape-copy": (
        "sv::stories260k-rtl-the-reference-tape-contains-nine-bit-tokens-after-any-binary-history",
        "sv::stories260k-rtl-a-cached-token-copy-retires-the-reference-word",
        "sv::stories260k-rtl-every-cached-ordinary-alu-slot-retires-the-reference-word",
        "sv::stories260k-rtl-every-occupied-tape-word-matches-at-the-next-accepted-launch",
    ),
    "source-cached-step-iterative": (
        "sv::s260-a-cached-iterative-operation-issues-the-exact-first-request-word",
        "sv::s260-a-cached-divider-issues-the-exact-second-request-word",
        "sv::stories260k-rtl-every-cached-divider-or-square-root-slot-retires-the-reference-word",
        "sv::stories260k-rtl-a-cached-iterative-slot-restores-both-idle-units-at-retirement",
    ),
    "source-cached-step-rom-products": (
        "sv::s260-an-aligned-explicit-weight-product-issues-its-reference-weight",
        "sv::stories260k-rtl-all-eleven-cached-trained-weight-products-retire-the-reference-word",
        "sv::stories260k-rtl-all-eight-cached-rotary-products-retire-the-reference-word",
    ),
    "source-cached-step-exponential": (
        "sv::s260-a-cached-lookup-clamps-the-reference-scalar-on-clock-two",
        "sv::stories260k-rtl-both-cached-exponential-lookups-retire-the-reference-word",
    ),
    "source-cached-step-embedding": (
        "sv::s260-a-cached-embedding-fetch-captures-the-reference-token",
        "sv::stories260k-rtl-every-cached-embedding-slot-retires-the-trained-coefficient",
    ),
    "source-cached-step-slot-retirement": (
        "sv::s260-the-cached-step-retirement-proofs-cover-all-104-sites",
        "sv::stories260k-rtl-every-cached-instruction-prefix-executes-and-retires-correctly",
    ),
    "source-cached-step-exponential-safety": (
        "sv::stories260k-rtl-each-cached-instruction-prefix-preserves-exponential-safety",
    ),
    "source-cached-step-arithmetic": (
        "sv::stories260k-rtl-a-cached-step-retires-every-reference-result-and-matches-commit-timing",
    ),
    "source-cached-step-uart": (
        "sv::stories260k-rtl-cached-step-retirements-uart-and-clear-follow-the-reference-from-external-inputs",
    ),
    "source-cached-step-launch-and-winner": (
        "sv::stories260k-rtl-an-accepted-step-establishes-the-cached-running-invariants",
        "sv::stories260k-rtl-a-cached-step-commit-drives-the-fresh-greedy-token",
    ),
    "source-cached-step-commit-invariants": (
        "sv::stories260k-rtl-a-cached-step-commit-establishes-the-entire-next-cache",
        "sv::stories260k-rtl-a-cached-step-commit-establishes-the-entire-next-tape",
        "sv::stories260k-rtl-a-cached-step-commit-restores-the-command-tape-cache-and-arithmetic-invariants",
    ),
    "source-cached-command-boundaries": (
        "sv::stories260k-rtl-binary-command-clocks-preserve-all-next-step-premises",
        "sv::stories260k-rtl-a-reset-pin-establishes-all-next-step-premises",
        "sv::stories260k-rtl-every-cached-commit-restores-all-next-step-premises",
        "sv::stories260k-rtl-a-clear-interrupting-any-cached-step-restores-all-next-step-premises",
        "sv::stories260k-rtl-an-accepted-command-starts-the-next-cached-step-with-all-its-premises",
    ),
    "source-cached-step-commit-record": (
        "sv::stories260k-rtl-every-cached-commit-clock-satisfies-v2-and-commits-a-fresh-greedy-token",
    ),
    "source-cached-step-interior-records": (
        "sv::stories260k-rtl-every-interior-cached-step-clock-has-idle-tx-and-no-effects",
        "sv::stories260k-rtl-every-nonterminal-cached-writeback-clock-satisfies-v2",
    ),
    "source-cached-step-local-read-rows": (
        "sv::stories260k-rtl-every-cached-local-read-row-matches-the-reference",
    ),
    "source-cached-step-fetch-controls": (
        "sv::s260-every-aligned-compute-clock-is-fetch-issue-interior-or-retirement",
        "sv::s260-a-cached-fetch-clock-has-only-read-effects",
    ),
    "source-cached-step-tape-read-rows": (
        "sv::stories260k-rtl-every-cached-tape-read-row-matches-the-reference",
    ),
    "source-cached-step-cache-read-rows": (
        "sv::stories260k-rtl-every-cached-cache-read-row-matches-the-reference",
        "sv::stories260k-rtl-all-cached-cache-bank-reads-match-the-reference",
    ),
    "source-cached-step-rotary-read-rows": (
        "sv::stories260k-rtl-every-cached-rotary-read-row-matches-the-reference",
    ),
    "source-cached-step-read-records": (
        "sv::stories260k-rtl-every-cached-weight-read-row-matches-the-reference",
        "sv::stories260k-rtl-every-cached-exponential-read-row-matches-the-reference",
        "sv::stories260k-rtl-all-cached-rom-reads-match-the-reference",
        "sv::stories260k-rtl-the-cached-source-observer-reads-exactly-the-reference-port-rows",
    ),
    "source-cached-step-second-fetch-record": (
        "sv::stories260k-rtl-every-cached-second-fetch-clock-satisfies-v2",
    ),
    "source-cached-step-first-fetch-record": (
        "sv::s260-first-fetch-v2-condition-at-any-program-site",
        "sv::stories260k-rtl-every-cached-first-fetch-clock-satisfies-v2",
    ),
    "source-cached-step-issue-addresses": (
        "sv::s260-a-cached-issue-after-two-fetches-has-the-exact-saved-read-rows",
        "sv::s260-an-aligned-issue-uses-the-reference-operand-addresses-from-saved-reads",
        "sv::s260-the-aligned-issue-target-is-the-reference-destination",
    ),
    "source-cached-step-issue-history": (
        "sv::s260-a-cached-age-two-clock-follows-the-two-live-fetch-pins",
        "sv::s260-cached-age-two-observer-history-keeps-the-two-actual-fetches",
    ),
    "source-cached-step-issue-observation": (
        "sv::s260-both-units-are-idle-before-any-cached-issue-clock",
        "sv::stories260k-rtl-every-cached-issue-clock-has-one-matched-operation-with-the-exact-addresses",
    ),
    "source-cached-step-operand-sampling": (
        "sv::s260-each-real-direct-bus-samples-the-exact-cached-reference-argument",
        "sv::s260-cached-issue-samples-the-indexed-rom-response-after-its-two-fetches",
    ),
    "source-cached-step-issue-record": (
        "sv::s260-each-cached-observed-issue-operand-value-matches",
        "sv::stories260k-rtl-every-cached-issue-clock-satisfies-v2",
    ),
    "source-cached-step-running-trace": (
        "sv::stories260k-rtl-each-uncancelled-cached-running-clock-satisfies-v2",
        "sv::stories260k-rtl-every-uncancelled-cached-step-segment-satisfies-v2",
        "sv::s260-a-live-reference-run-extends-on-a-released-pin-without-clear",
    ),
    "source-inference-only": (
        "sv::stories260k-rtl-inference-only",
        "sv::stories260k-rtl-post-reset-physical-tx-and-ordered-effects-follow-the-reference",
        "sv::stories260k-rtl-board-inference-only-from-the-first-reset-edge",
    ),
    "source-write-coverage": (
        "sv::stories260k-rtl-all-mutable-memory-writes-have-observed-ports",
    ),
}
PREFACE = """(include-book "centaur/sv/portcullis" :dir :system)
(include-book "centaur/fgl/portcullis" :dir :system)
(include-book "projects/sat/lrat/portcullis" :dir :system)
"""


def prerequisite_order(books):
    ordered = {}
    def visit(key):
        if key in ordered:
            return
        book = books[key]
        for dependency in book["imports"].values():
            visit(dependency)
        for step in book["preamble"]:
            if step[0] == "project":
                visit(step[1])
        ordered[key] = book

    for name in PREREQUISITES:
        visit(f"stage-02/{name}")
    for key in MODEL_PREREQUISITES:
        visit(key)
    return ordered


def snapshot_public_evidence(evidence, snapshot):
    """Copy the bytes covered by the pinned public tree into the replay workspace."""
    if not evidence.is_dir():
        raise ValueError(f"Missing public fit14 evidence directory: {evidence}")
    manifest = []
    for source in sorted(evidence.rglob("*"), key=lambda path: path.relative_to(evidence).as_posix()):
        mode = source.lstat().st_mode
        if stat.S_ISDIR(mode):
            continue
        if not stat.S_ISREG(mode):
            raise ValueError(f"Non-regular file in public fit14 evidence: {source}")
        name = source.relative_to(evidence).as_posix()
        data = source.read_bytes()
        manifest.append([name, sha256(data).hexdigest()])
        target = snapshot / name
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(data)
    projection = json.dumps(manifest, separators=(",", ":")).encode("ascii")
    if sha256(projection).hexdigest() != PUBLIC_EVIDENCE_TREE_SHA256:
        raise ValueError(f"Public fit14 evidence differs from revision {PUBLIC_EVIDENCE_REVISION}")


def authenticate_project(project):
    manifest_path = HERE / "project" / "inputs.json"
    manifest = manifest_path.read_bytes()
    if sha256(manifest).hexdigest() != SOURCE_MANIFEST_SHA256:
        raise ValueError("Incorrect qualified fit14 source manifest")
    if (project / "inputs.json").read_bytes() != manifest:
        raise ValueError("Staged project manifest differs from qualified fit14")
    for name, digest in json.loads(manifest).items():
        if sha256((project / name).read_bytes()).hexdigest() != digest:
            raise ValueError(f"Staged fit14 input changed: {name}")


def verify_system_sources(scripts, books):
    subprocess.run(
        [sys.executable, "-I", "-B", str(scripts / "prepare-system.py"), "--books", str(books)],
        check=True,
    )


def replay_preface(replay, work):
    directories = {
        "fit14-source-front": replay["book_path"](work, "stage-02/board-pins").parent,
        "fit14-model-data": replay["book_path"](work, "stage-02/rom-inputs").parent,
        "fit14-source-library": work / "books" / "stage-02",
        "fit14-model-library": work / "books",
    }
    return PREFACE + "".join(
        f"(add-include-book-dir :{tag} {replay['lisp_string'](str(path) + '/')})\n"
        for tag, path in directories.items()
    )


def verify_load_inventory(replay, graph, work, inventory):
    expected = {
        replay["book_path"](work, key).with_suffix(".lisp"):
        graph["sources"][book["source"]]
        for key, book in prerequisite_order(graph["books"]).items()
    }
    expected.update({
        work / f"{book}.lisp": sha256((HERE / f"{book}.lisp").read_bytes()).hexdigest()
        for book in THEOREMS
    })
    canonical = {path.resolve(strict=True): digest for path, digest in expected.items()}
    if len(canonical) != len(expected):
        raise ValueError("Distinct ACL2 project books must resolve to distinct source files")
    expected = canonical
    project_loads = set()
    system_loads = set()
    for entry in inventory.read_text().splitlines():
        kind, name = entry.split(" ", 1)
        if kind == "SYSTEM":
            system_loads.add(name)
            continue
        if kind != "FILE" or not Path(name).is_absolute():
            raise ValueError(f"Invalid ACL2 load entry: {entry}")
        path = Path(name).resolve(strict=True)
        if path not in expected:
            raise ValueError(f"Unexpected ACL2 project book: {path}")
        project_loads.add(path)
    if missing := expected.keys() - project_loads:
        raise ValueError(f"Missing ACL2 project books: {sorted(str(path) for path in missing)}")
    for path, digest in expected.items():
        if sha256(path.read_bytes()).hexdigest() != digest:
            raise ValueError(f"Incorrect source for loaded ACL2 book: {path}")
    manifest = "".join(f"{name}\n" for name in sorted(system_loads)).encode()
    if len(system_loads) != SYSTEM_LOAD_COUNT or sha256(manifest).hexdigest() != SYSTEM_LOAD_SHA256:
        raise ValueError(f"Incorrect ACL2 Community Books load inventory: {inventory}")
    print(f"Verified {len(project_loads)} project and {len(system_loads)} system books.", flush=True)


def verify_readback(replay, graph, acl2, work, scripts, output):
    inventory = output / "readback.paths"
    log = output / "readback.log"
    commands = [
        replay_preface(replay, work),
        (scripts / "readback.lsp").read_text(),
        *(replay["include"](work / book) for book in THEOREMS),
        *(f"(assert-event (getpropc '{event} 'theorem nil (w state)))"
          for events in THEOREMS.values() for event in events),
        (HERE / "readback.lsp").read_text(),
        f"(fit14-save-book-paths {replay['lisp_string'](str(inventory))} state)",
        "(value-triple :stories260k-rtl-readback-ok)",
        "(good-bye 0)",
    ]
    replay["run_acl2"](acl2, work, "\n".join(commands) + "\n", log)
    replay["check_log"](log)
    if "ACL2 !> :STORIES260K-RTL-READBACK-OK" not in log.read_text():
        raise RuntimeError(f"Missing fresh readback marker: {log}")
    verify_load_inventory(replay, graph, work, inventory)
    print(f"Fresh source-RTL readback passed: {log}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for option in ("acl2", "evidence", "project", "primitives", "work"):
        parser.add_argument("--" + option, required=True, type=Path)
    parser.add_argument("--prepare-only", action="store_true",
                        help="verify and stage replay inputs, then exit before ACL2 certification")
    args = parser.parse_args()
    acl2, evidence, project, primitives, work = (
        path.resolve() for path in
        (args.acl2, args.evidence, args.project, args.primitives, args.work)
    )
    if any(char.isspace() for char in str(work)):
        parser.error("Use a space-free scratch path for ACL2")
    authenticate_project(project)
    work.mkdir()
    snapshot = work / "public-evidence"
    snapshot_public_evidence(evidence, snapshot)
    scripts = snapshot / "replay"
    system_books = Path(os.environ["ACL2_SYSTEM_BOOKS"]).resolve()
    verify_system_sources(scripts, system_books)
    replay = runpy.run_path(str(scripts / "rebuild-loaded.py"))
    check = replay["CHECK"]
    graph = check["verify"]()
    frontend = system_books / "centaur/sv/vl/svstmt-compile.lisp"
    expected_frontend = json.loads((scripts / "source-map.json").read_text())["corrected_frontend_sha256"]
    if check["digest"](frontend) != expected_frontend:
        raise ValueError("Incorrect ACL2 Community Books front end")
    hardware = work / "hdl"
    hardware.mkdir()
    prepare = runpy.run_path(str(scripts / "prepare-ancestor-hardware.py"))
    manifest = replay["HARDWARE"]
    vendor = prepare["checked_bytes"](
        primitives, manifest["external_sources"]["prim_sim.v"]
    ).decode(errors="replace")
    generated = prepare["vendor_outputs"](vendor)
    source_books = ("board-pins.lisp", "square-slot.lisp")
    required = set()
    for book in source_books:
        inputs = manifest["books"][book]
        required.update(inputs["direct"] + inputs["headers"])
    for name in sorted(required):
        if name in ("macro-interfaces.sv", "board-primitives.sv"):
            data = generated[name].encode()
        else:
            data = (project / name).read_bytes()
            if name in ("gowin_pll.v", "gowin_pll_mod.v"):
                data = prepare["instance_parameters"](data.decode()).encode()
        if sha256(data).hexdigest() != manifest["files"][name]["sha256"]:
            raise ValueError(f"Prepared RTL differs from the certified input: {name}")
        (hardware / name).write_bytes(data)
    print(f"Authenticated and prepared {len(required)} source RTL inputs.", flush=True)

    for image in ("weights.hex", "exp.hex", "cos.hex", "sin.hex"):
        shutil.copyfile(project / image, work / image)
    if args.prepare_only:
        print("Prepared RTL replay inputs. Certification is a separate step.", flush=True)
        return

    os.environ["ASDF_OUTPUT_TRANSLATIONS"] = f"/:{work / 'asdf'}/"
    for key, book in prerequisite_order(graph["books"]).items():
        result = replay["certify"](work, key, book, acl2, hardware)
        print(json.dumps(result), flush=True)

    preface = replay_preface(replay, work)
    for name in ("satlink-cadical.sh", "normalize-lrat.py"):
        shutil.copyfile(scripts / name, work / name)
    for book in THEOREMS:
        shutil.copyfile(HERE / (book + ".lisp"), work / (book + ".lisp"))
        command = preface + (
            f'(certify-book "{book}" ? nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)\n'
            "(good-bye 0)\n"
        )
        log = work / (book + ".log")
        replay["run_acl2"](acl2, work, command, log)
        replay["check_log"](log)
        if not (work / (book + ".cert")).is_file():
            raise RuntimeError(f"Missing certificate: {book}")

    verify_readback(replay, graph, acl2, work, scripts, work)


if __name__ == "__main__":
    main()
