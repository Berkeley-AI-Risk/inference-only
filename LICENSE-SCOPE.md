# Project license and scope

Copyright 2026 Wes Holliday.

The project-owned custom hardware implementation, reference/quantization code, host applications, tests, proof infrastructure, documentation and supplied board photograph are licensed under the [Apache License, Version 2.0](LICENSE). Personal metadata was removed from the photograph. Its inclusion in the owner's grant is separate from that privacy treatment. See [NOTICE](NOTICE).

This grant applies to the project-owned portions. It does not replace the
separate provenance or terms of:

- The SimpleStories model image, tokenizer and model-derived numerical tables.
- The TLM26 checkpoint, tokenizer, source and model-derived data, with their
  upstream MIT declaration and preserved source license. See its
  [dependency notices](demos/tlm26-moe/NOTICES.md).
- The Qwen checkpoint, tokenizer and model-derived data, under the upstream
  Apache-2.0 license.
- The Berkeley HardFloat arithmetic modules in the [Ergo die](research/reusable-die/ergo-die/README.md#guide),
  under their retained BSD-style terms.
- The Qwen3-1.7B demonstration's Berkeley HardFloat arithmetic modules and
  AWS integration files, under their retained BSD-style and AWS terms.
- The [Intel arithmetic library](evidence/simplestories-g50-history/books/rms-root-library.lisp)
  used by the G50 proof, under its retained MIT/X11 license.
- The MIT-licensed BearSSL S-box adapted in the encrypted-memory AES circuits.
- The adapted Sipeed/GOWIN board constraints and retained third-party notices.
- Third-party elements embodied in the device-specific FPGA configurations and the stories260K [fit14 greedy](evidence/stories260k-fit14/replay/NOTICES.md) and [fit03 temperature-one](evidence/stories260k-fit03/README.md#provenance) proof netlists.
- GOWIN tools, IP and libraries obtained separately for programming or rebuilding.
- The separately installed openFPGALoader recovery tool and its dependencies.
- Separately installed Python packages and verification tools.

[THIRD-PARTY-NOTICES.md](THIRD-PARTY-NOTICES.md) and the
[Qwen3-1.7B notices](demos/qwen3-1.7b/NOTICES.md) identify these distinctions.
Nothing here decides the copyrightability of weights, numerical facts or
cryptographic hashes, or grants rights in independently supplied vendor tools.
