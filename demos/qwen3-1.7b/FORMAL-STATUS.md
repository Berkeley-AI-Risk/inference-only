# Qwen3-1.7B verification scope

[Guide](README.md) · [Hardware](HARDWARE.md) · [Validation](VALIDATION.md)

The [decoder check](../../tools/model_size_reuse/run.py) compares a generated
address decoder with [qwen_model_address.sv](hardware/design/qwen_model_address.sv)
after reset. The [decoder inputs](../../tools/model_size_reuse/SOURCE.json)
and [protected simulation inputs](variants/protected-kv-simulation/SOURCE-INPUTS.json)
identify the same source, with SHA-256 prefix `16a89ff5`.

That check concerns address arithmetic. It leaves open the delivery of
authenticated operands to every consumer, correct reset across clock domains,
and correspondence of the routed FPGA to the selected source. The
[finite simulation](variants/protected-kv-simulation/README.md) and
[board trials](VALIDATION.md) cover only the cases they exercise.
