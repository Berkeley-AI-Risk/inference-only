// internal review. link_entropy_source as instantiated in the die: in the ASIC its sample port is wired to
// the on-die TRNG macro (link_trng); on the FPGA (EMULATION = 1) there is no TRNG and the host's
// bind-time material, mixed with the die's emulation seed label, is used instead (labelled emulation,
// see link_entropy_source).
// k3-lka1-z2 (Z43): clear is the die's flush; it aborts the source's command in progress (link_entropy_source).
module link_entropy_die #(parameter bit EMULATION = 1) (
    input  logic clk, rst_n, clear,
    input  logic cmd_valid, cmd_gen, output logic cmd_ready,
    input  logic [255:0] emu_material, emu_label,
    output logic done, output logic [255:0] out_word,
    output logic seeded, fault
);
    logic trng_valid, trng_ready;
    logic [31:0] trng_sample;
    if (EMULATION) begin: emulation
        assign trng_valid = 1'b0;
        assign trng_sample = '0;
    end else begin: asic
        link_trng noise(.clk, .rst_n, .ready(trng_ready), .valid(trng_valid), .sample(trng_sample));
    end
    link_entropy_source #(.EMULATION(EMULATION)) source(.clk,.rst_n,.clear,.cmd_valid,.cmd_gen,.cmd_ready,.emu_material,.emu_label,
        .trng_valid,.trng_sample,.trng_ready,.done,.out_word,.seeded,.fault);
endmodule

// Placeholder for the ASIC TRNG macro (noise source plus its SP 800-90B start-up and continuous
// health tests). It never asserts valid here, so an ASIC-mode build without the macro stalls in its
// first SEED and never links.
module link_trng (
    input logic clk, rst_n, ready,
    output logic valid, output logic [31:0] sample
);
    assign valid = 1'b0;
    assign sample = '0;
endmodule
