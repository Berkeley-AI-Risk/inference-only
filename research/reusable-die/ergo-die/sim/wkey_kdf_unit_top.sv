// wkey_kdf_unit_top: unit test top for rtl/ergo_wkey_kdf.sv. SIMULATION ONLY.
// ergo_admit_digest over an awic_root_digest_rom of ROOT_BLOCKS entries, through a qwen_sha256_pipeline (as
// ergo_controls wires it, without the verifier), and ergo_wkey_kdf_gate fed with that digest, or with the bench's
// ext_digest when use_ext is high (key-separation vectors). Bench: sim/tb_wkey_kdf.cpp, build: sim/build_wkey_kdf.sh.
module wkey_kdf_unit_top #(
    parameter int ROOT_PAGES      = 8,
    parameter int ROOTS_PER_BLOCK = 4,
    parameter     DIGEST_FILE     = "digests.hex",
    parameter logic [255:0] MODEL_TAG = 256'h2b6e1f1f9a0fd1a3b3f84b8a2e5f0c6d9c4e7a1b2c3d4e5f60718293a4b5c6d7
)(
    input  logic clk, rst_n, session_n,
    input  logic fold_start, fold_clear,
    input  logic stall,                     // hold the pipeline's request port not ready this clock
    output logic fold_valid, fold_fault, output logic [255:0] fold_digest,
    input  logic erased, erased_b, admitted, all_banks_ready,
    input  logic use_ext, input logic [255:0] ext_digest,
    input  logic [255:0] model_id, layout_id,
    input  logic [31:0] build_word,
    input  logic provision_valid, output logic provision_ready, input logic [255:0] wkey, wkey_salt,
    output logic lane_key_valid, output logic [255:0] lane_key, output logic keyed, gate_fault
);
    localparam int ROOT_BLOCKS = (ROOT_PAGES + ROOTS_PER_BLOCK - 1) / ROOTS_PER_BLOCK;
    logic [31:0] rom_index;
    logic [255:0] rom_digest, req_init, rsp_digest;
    logic [511:0] req_block;
    logic req_valid, req_ready, rsp_valid, active, sha_ready;
    assign req_ready = sha_ready && !stall;
    logic [15:0] rsp_tag;
    awic_root_digest_rom #(.ENTRIES(ROOT_BLOCKS), .FILE(DIGEST_FILE)) rom(.clk, .index(rom_index), .digest(rom_digest));
    qwen_sha256_pipeline sha(.clk, .rst_n, .clear(fold_clear), .in_valid(req_valid && !stall), .in_ready(sha_ready),
        .block_data(req_block), .initial_state(req_init), .in_tag(16'hFFFF), .out_valid(rsp_valid), .out_ready(1'b1),
        .final_state(rsp_digest), .out_tag(rsp_tag),
        /* verilator lint_off PINCONNECTEMPTY */ .busy() /* verilator lint_on PINCONNECTEMPTY */);
    ergo_admit_digest #(.ROOT_PAGES(ROOT_PAGES), .ROOTS_PER_BLOCK(ROOTS_PER_BLOCK), .ROOT_BLOCKS(ROOT_BLOCKS),
        .MODEL_TAG(MODEL_TAG)) fold(.clk, .rst_n, .clear(fold_clear), .start(fold_start), .active,
        .rom_index, .rom_digest, .req_valid, .req_ready, .req_block, .req_init, .rsp_valid, .rsp_digest, .rsp_tag,
        .digest_valid(fold_valid), .digest(fold_digest), .fault(fold_fault));
    wire [255:0] dig = use_ext ? ext_digest : fold_digest;
    wire adm = admitted && (use_ext || fold_valid);
    ergo_wkey_kdf_gate gate(.clk, .rst_n, .session_n, .erased(erased && adm), .erased_b(erased_b && adm), .admitted(adm),
        .model_id, .layout_id, .admit_digest(dig), .build_word, .all_banks_ready, .provision_valid, .provision_ready,
        .wkey_master(wkey), .wkey_salt, .lane_key_valid, .lane_key, .keyed, .fault(gate_fault));
    /* verilator lint_off UNUSEDSIGNAL */
    wire unused = active;
    /* verilator lint_on UNUSEDSIGNAL */
endmodule
