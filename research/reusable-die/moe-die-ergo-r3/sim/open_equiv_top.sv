// open_equiv_top: the hardened qwen_weight_page_open and ergo_page_open (PAGE_BEATS=1024) side by side on the same
// inputs (revision 2, the design team). tb_open_equiv.cpp compares every output on every clock.
module open_equiv_top #(parameter bit PRIVATE_VERIFY_BUFFER=1) (
    input logic clk, session_n,
    input logic key_valid, input logic [255:0] private_key,
    input logic page_valid, input logic [31:0] requested_page, input logic [127:0] expected_tag,
    input logic beat_valid, input logic [511:0] ciphertext, input logic beat_last,
    input logic plain_ready,
    output logic a_key_ready, a_page_ready, a_beat_ready, a_plain_valid, a_fault,
    output logic [511:0] a_plaintext, output logic [31:0] a_plain_page, output logic [9:0] a_plain_index,
    output logic b_key_ready, b_page_ready, b_beat_ready, b_plain_valid, b_fault,
    output logic [511:0] b_plaintext, output logic [31:0] b_plain_page, output logic [9:0] b_plain_index
);
    qwen_weight_page_open #(.PRIVATE_VERIFY_BUFFER(PRIVATE_VERIFY_BUFFER)) a(.clk, .session_n, .key_valid,
        .key_ready(a_key_ready), .private_key, .page_valid, .page_ready(a_page_ready), .requested_page, .expected_tag,
        .beat_valid, .beat_ready(a_beat_ready), .ciphertext, .beat_last, .plain_valid(a_plain_valid), .plain_ready,
        .plaintext(a_plaintext), .plain_page(a_plain_page), .plain_index(a_plain_index), .fault(a_fault));
    // This isolated equivalence test intentionally uses the same Qwen fixture on both sides.
    ergo_page_open #(.MODEL(256'h611c8b86025f279bd109b74eeacba9f799029661ce1000ac03a1ece93cce19df),
                     .LAYOUT(256'h47127659a112aa4911bfe17ccff569dbd47665eba7a983358a0f30d4fca90c0a),
                     .PAGE_BEATS(1024), .PRIVATE_VERIFY_BUFFER(PRIVATE_VERIFY_BUFFER)) b(.clk, .session_n, .key_valid,
        .key_ready(b_key_ready), .private_key, .page_valid, .page_ready(b_page_ready), .requested_page, .expected_tag,
        .beat_valid, .beat_ready(b_beat_ready), .ciphertext, .beat_last, .plain_valid(b_plain_valid), .plain_ready,
        .plaintext(b_plaintext), .plain_page(b_plain_page), .plain_index(b_plain_index), .fault(b_fault));
endmodule
