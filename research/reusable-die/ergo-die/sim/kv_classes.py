"""Emit a small bench using the die's own fault-class expressions.

The 12 inputs are status indications after the datapath checks. Unrelated
control sources are idle. Exercise the real counter with its emulated cell.
This does not model the producers of the status signals or prove that a
particular K/V input can reach a status.
"""
from pathlib import Path
import re

rtl = Path(__file__).resolve().parents[1] / "rtl"


def expression(module, pattern):
    source = (rtl / f"ergo_{module}.sv").read_text()
    matches = re.findall(pattern, re.sub(r"//[^\n]*", "", source))
    if len(matches) != 1:
        raise SystemExit(f"{module}: expected exactly one {pattern}, found {len(matches)}")
    return matches[0].strip()


def signal(module, name):
    return expression(module, rf"\b(?:assign|wire)\s+{name}\s*=\s*([^;]+);")


print("""module tb_kv_classes;
    logic clk, rst_n, want, die_error, die_error_b;
    logic [11:0] status;
    wire kv_internal, ao_logic_fault, attn_err, num_err;
    wire ao_protocol_fault, kv_fault, link_fault, tok_bad, core_fault, hide_fault, layout_bad, permit_rail_bad;
    assign {kv_internal, ao_logic_fault, attn_err, num_err,
            ao_protocol_fault, kv_fault, link_fault, tok_bad, core_fault, hide_fault, layout_bad, permit_rail_bad} = status;
    wire live_ra = want, live_rb = want, live_q = want;
    wire pair_fault_a = 0, pair_fault_b = 0, pair_bad_now = 0, lp_fault_l = 0, lka_token_bad = 0;
    wire lka_fault = 0, adm_error = 0, kv_entropy_fault = 0, kdf_fault = 0, ad_fault = 0;
    wire ent_unit_fault = 0, ent_seen_q = 0, lane_fault = 0, g_fault = 0, lp_fault_d = 0, clk_bad = 0;
    logic l_seen_q;""")
for module, names in (("die_dp", ("kv_logic_fault", "dp_fault_d")), ("die_top", ("fault_l",))):
    for name in names:
        print(f"    wire {name} = {signal(module, name)};")
for name in ("die_fault", "num_fault"):
    rhs = expression("die_top", rf"\.{name}\(([^,;]+)\)\s*,")
    print(f"    wire {name} = {rhs};")
for name in ("fault_terms_d", "fc_fault_l", "fc_fault_d"):
    print(f"    wire {name} = {signal('controls', name)};")
seen = expression("controls", r"always_ff\s*@\(posedge clk\)\s*(l_seen_q\s*<=\s*[^;]+;)")
print(f"    always_ff @(posedge clk) {seen}")
print("""
    wire allow_a, allow_b, stopped, backing_off, back_soon, self_fault, rec_pending;
    wire [7:0] l_count, d_count;
    ergo_fault_counter #(.EMULATION(1), .FREE_FAULTS(255)) counter (
        .clk, .rst_n, .want, .fault_l(fc_fault_l), .fault_d(fc_fault_d), .token_taken(1'b0),
        .allow_a, .allow_b, .stopped, .backing_off, .back_soon, .self_fault, .l_count, .d_count, .rec_pending);

    task automatic tick;
        #1; clk = 1; #1; clk = 0;
        if (rst_n && (self_fault || stopped)) $fatal(1, "unexpected stop");
    endtask

    logic [7:0] expected_l, expected_d;
    task automatic event_check(input logic [11:0] value);
        want = 1;
        repeat (48) tick();
        if (!allow_a || !allow_b) $fatal(1, "counter did not open");
        status = value;
        if (|value[11:8]) expected_l++;
        else expected_d++;
        tick();
        // Model revocation following the event, including a trailing indication.
        die_error = 1; die_error_b = 1;
        repeat (40) tick();
        want = 0; status = 0;
        repeat (4) tick();
        die_error = 0; die_error_b = 0;
        repeat (40) tick();
        if (rec_pending || d_count != expected_d || l_count != expected_l)
            $fatal(1, "status %h got L=%d D=%d, want L=%d D=%d", value, l_count, d_count, expected_l, expected_d);
    endtask

    initial begin
        clk = 0; want = 0; rst_n = 0; die_error = 0; die_error_b = 0;
        status = 0; expected_l = 0; expected_d = 0;
        tick(); rst_n = 1; want = 1;
        for (int mask = 0; mask < 4096; mask++) begin
            status = 12'(mask); #1;
            if (fc_fault_l != (|status[11:8]) || fc_fault_d != (!(|status[11:8]) && (|status[7:0])))
                $fatal(1, "classification %h", status);
        end
        status = 0; want = 0;
        repeat (8) tick();
        for (int i = 0; i < 12; i++) event_check(12'd1 << i);
        event_check(12'b1000_01000000); // K/V integrity and K/V fault
        event_check(12'b0100_10100000); // response integrity, protocol and link
        $display("PASS 4096 status combinations, 14 held events, D=%0d L=%0d", d_count, l_count);
        $finish;
    end
endmodule""")
