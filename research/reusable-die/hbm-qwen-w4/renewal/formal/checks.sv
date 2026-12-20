// Monitor over the flattened service and admission RTL. The extra probe
// ports are read-only and come from "expose" in proof.ys.
module checks(
    input logic clk,por_n,clear,revoke,
    input logic [255:0] grant_key,
    input logic [127:0] card_id,
    input logic keys_ready,key_fault,
    input logic [15:0] boot_epoch,
    input logic grant_valid,input logic [2559:0] grant_data,
    input logic cmd_valid,input logic [1:0] cmd,input logic [17:0] cmd_token,
    input logic out_ready,
    input logic [3:0] die_ready,die_complete,die_fault,
    input logic [71:0] predictions,
    input logic link_fault,
    output wire invariant_ok, reset_ok, gate_ok, admission_ok, service_ok,
    output wire held_renewal, revoked_reply, final_transfer
);
    wire purge, grant_ready, cmd_ready, out_valid, fault, start, retire, permit;
    wire [17:0] out_token, token;
    wire [11:0] position, erase_idx;
    wire [31:0] session;
    wire processing, publish, pending, valid_q, trip;
    wire [17:0] reply, next_token;
    wire [12:0] count;
    wire [7:0] state, mode, status;
    wire [15:0] gen, gen_n;
    wire [11:0] scrub_idx, scrub_n;
    wire [63:0] age, age_n, deadline, deadline_n;
    wire [31:0] serial, serial_n;
    wire booted, failed, opened, bad_frame;
    wire [2559:0] plain;
    q533_service dut(
        .\authority.state (state), .\authority.mode (mode),
        .\authority.pending (status), .\authority.booted (booted),
        .\authority.gen_q (gen), .\authority.gen_n (gen_n),
        .\authority.erase_idx (scrub_idx), .\authority.erase_n (scrub_n),
        .\authority.age_q (age), .\authority.age_n (age_n),
        .\authority.until_q (deadline), .\authority.until_n (deadline_n),
        .\authority.serial_q (serial), .\authority.serial_n (serial_n),
        .\authority.failed (failed), .\authority.opened (opened),
        .\authority.bad_frame (bad_frame), .\authority.plain (plain), .*
    );

    wire scrub = state == 8'h1e, ready = state == 8'h2d, checking = state == 8'h33;
    wire active = state == 8'h4b, locked = state == 8'h55;
    wire renewable = mode == 8'h5a, legacy = mode == 8'ha5, busy = status == 8'hc3;
    wire can_extend = renewable && serial != 32'hffffffff;
    wire empty = !processing && !publish && !pending && !valid_q &&
                 reply == 0 && next_token == 0 && token == 0 && count == 0;

    // This invariant is proved from synchronous reset and preserved by one
    // arbitrary transition. It is never assumed in the reset proof.
    assign invariant_ok =
        (scrub || ready || checking || active || locked) &&
        (scrub || locked || (booted && !failed)) &&
        (gen != 0 && gen == ~gen_n && scrub_idx == ~scrub_n) &&
        (age == ~age_n && deadline == ~deadline_n && serial == ~serial_n) &&
        ((checking || active) ? (renewable || legacy) : mode == 0) &&
        (status == 8'h3c || (busy && active && can_extend)) &&
        (!legacy || serial == 0) &&
        (active ? age < deadline : (age == 0 && deadline == 0 && serial == 0)) &&
        (!valid_q || (pending && !processing)) && (!processing || pending);
    assign reset_ok = scrub && scrub_idx == 0 && !booted && gen == 1 &&
                      !failed && !trip && empty;

    // Specify the policy at the opener interface. Use a widened sum for the
    // per-verdict bound independently of the RTL's subtraction.
    localparam [64:0] CAP = 65'd3600000000000;
    wire identity_ok =
        plain[255:0] == 256'h611c8b86025f279bd109b74eeacba9f799029661ce1000ac03a1ece93cce19df &&
        plain[511:256] == 256'h47127659a112aa4911bfe17ccff569dbd47665eba7a983358a0f30d4fca90c0a &&
        plain[639:512] == card_id && plain[671:640] == session;
    wire [31:0] number = plain[703:672];
    wire [63:0] proposed = plain[863:800];
    wire v1 = legacy && plain[735:704] == 32'h00010001 &&
              number != 0 && plain[2559:736] == 0;
    wire v2 = renewable && plain[735:704] == 32'h00020001 && plain[2559:864] == 0;
    wire normal = por_n && !clear && !trip && !revoke && !key_fault &&
                  boot_epoch == session[31:16];
    wire healthy = normal && keys_ready && !bad_frame;
    wire admit = checking && healthy && opened && identity_ok &&
                 (v1 || (v2 && number == 0 && plain[799:736] == 0 &&
                         proposed != 0 && proposed <= CAP));
    wire extension = can_extend && busy && identity_ok && v2 &&
                     number == serial + 1 && plain[799:736] == deadline &&
                     proposed > deadline && proposed <= {1'b0,age} + 65'd1 + CAP;
    wire authorized = active && healthy && age < deadline &&
                      (!grant_valid || can_extend) && (!opened || extension);
    wire last = active && age + 1 == deadline;
    wire keep_session = authorized && !last;
    wire transfer = grant_valid && grant_ready;

    // Publication is checked before the rising edge. Expiry permits a
    // transfer on the old grant's last edge. Revoke suppresses it even there.
    wire done = &die_complete;
    wire consensus = predictions == {4{predictions[17:0]}} && predictions[17:0] < 151936;
    wire live = authorized && die_fault == 0 && !link_fault &&
                (!done || (consensus && processing));
    wire available = live && !processing && !valid_q && (&die_ready);
    wire take = available && cmd_valid;
    wire append = cmd == 0 && cmd_token < 151936 && (!pending || count != 4095);
    wire step = cmd == 1 && cmd_token == 0 && pending;
    wire legal = !count[12] && (append || step);
    assign gate_ok =
        permit == authorized &&
        out_valid == (live && valid_q) && out_token == (out_valid ? reply : 18'd0) &&
        (!transfer || ready || (active && can_extend && !busy && !last)) &&
        cmd_ready == available && start == (take && pending && legal) &&
        retire == (live && processing && done) &&
        (!(revoke || clear || (active && (!authorized || last) && por_n)) || purge);

    // Exercise the same formal model in both directions. These are SAT
    // examples from invariant states. witness.sv separately starts at reset.
    assign held_renewal = keep_session && opened && extension && out_valid && !out_ready;
    assign revoked_reply = revoke && active && !last && opened && extension &&
                           valid_q && out_ready && !out_valid;
    assign final_transfer = last && opened && extension && out_valid && out_ready;

    // Sample expected state from this edge. Compare with actual registers
    // in frame 2 of an otherwise unconstrained two-frame SAT query.
    reg expect_admit, expect_keep, expect_stop, expect_locked, expect_busy;
    reg expect_check, expect_ready, expect_sweep, expect_clear, expect_trip;
    reg [11:0] next_scrub_idx, expected_erase;
    reg [63:0] expect_age, expect_deadline;
    reg [31:0] expect_serial, expect_session;
    reg [7:0] expect_mode;
    reg [15:0] previous_gen;
    reg expect_empty, expect_valid, expect_processing, expect_pending;
    reg expect_publish;
    reg [12:0] expect_count;
    reg [17:0] expect_reply, expect_token, expect_next;
    always @(posedge clk) begin
        expect_admit <= admit;
        expect_keep <= keep_session;
        expect_stop <= por_n && active && !keep_session;
        expect_locked <= por_n && (locked || key_fault || boot_epoch != session[31:16] ||
                                      ((checking || active) && !keys_ready));
        expect_check <= (ready && normal && transfer) || (checking && healthy && !opened);
        expect_ready <= normal && ((ready && !transfer) || (scrub && scrub_idx == 4095));
        expect_sweep <= normal && scrub && scrub_idx != 4095;
        next_scrub_idx <= scrub_idx + 1;
        expected_erase <= (!por_n || authorized) ? 12'd0 : erase_idx + 1;
        expect_clear <= por_n && (clear || trip || revoke ||
                                 (checking && (bad_frame || (opened && !admit))));
        expect_trip <= authorized && (!live || (take && !legal));
        expect_busy <= keep_session && !opened && (busy || transfer);
        expect_age <= age + 1;
        expect_deadline <= admit ? (v1 ? {32'd0,number} : proposed) :
                           (opened ? proposed : deadline);
        expect_serial <= opened ? serial + 1 : serial;
        expect_session <= session;
        expect_mode <= ready ? (grant_data[2384+:4] == 13 ? 8'h5a : 8'ha5) : mode;
        previous_gen <= gen;
        expect_empty <= !live;
        expect_valid <= live && ((valid_q && !out_ready) || (retire && publish));
        expect_reply <= (retire && publish) ? predictions[17:0] : reply;
        expect_processing <= live && (start || (processing && !retire));
        expect_pending <= live && (pending || (take && legal));
        expect_publish <= start ? step : publish;
        expect_count <= count + (retire ? 13'd1 : 13'd0);
        expect_token <= retire ? (publish ? predictions[17:0] : next_token) :
                        ((take && legal && !pending) ? cmd_token : token);
        expect_next <= start ? cmd_token : next_token;
    end
    assign admission_ok =
        active == (expect_admit || expect_keep) &&
        (!active || (session == expect_session && mode == expect_mode &&
                     deadline == expect_deadline)) &&
        (!expect_admit || (age == 0 && serial == 0 && empty)) &&
        (!expect_keep || (age == expect_age && serial == expect_serial)) &&
        busy == expect_busy &&
        ready == expect_ready && checking == expect_check &&
        (!checking || (mode == expect_mode && session == expect_session)) &&
        (!expect_sweep || (scrub && scrub_idx == next_scrub_idx)) &&
        (!expect_clear || locked || (scrub && scrub_idx == 0)) &&
        (!expect_stop || locked || (scrub && scrub_idx == 0 && gen == previous_gen + 1)) &&
        (!expect_locked || locked);
    assign service_ok =
        erase_idx == expected_erase && trip == expect_trip && valid_q == expect_valid &&
        (expect_empty ? empty :
            (publish == expect_publish && count == expect_count &&
             token == expect_token && next_token == expect_next)) &&
        (!valid_q || reply == expect_reply) &&
        processing == expect_processing && pending == expect_pending;
endmodule
