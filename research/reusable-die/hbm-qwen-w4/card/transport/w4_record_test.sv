// Simulation wrapper. No diagnostic ports are part of w4_record.
module w4_record_test #(parameter int FOLD=1) (
    input logic clk, rst_n, wipe, enable,
    input logic in_valid, output logic in_ready,
    input logic decrypt,
    input logic [255:0] key,
    input logic [31:0] session,
    input logic [1:0] src, dst,
    input logic [5:0] layer,
    input logic [3:0] kind,
    input logic [15:0] position, index,
    input logic [2559:0] in_data,
    output logic out_valid, input logic out_ready,
    output logic [2559:0] out_data,
    output logic fault, residue
);
    w4_record #(.FOLD(FOLD)) dut(.*);
    always_comb begin
        residue = |{dut.open_q,dut.control_par,dut.good_q,dut.tag_q,dut.check_q,
                     dut.header_q,dut.want_tag,dut.want_check,dut.data_q,dut.parity_q,
                     dut.seal_fold,dut.keys_q,dut.older_key,dut.current_key,dut.rc,
                     dut.expand_idx,dut.issue_idx,dut.recv_idx,dut.age,dut.due,
                     dut.h,dut.h2,dut.m,dut.m2,dut.mask,dut.check_pad,dut.digest,dut.mac};
        for (int i=0; i<14/FOLD; ++i)
            residue |= |{dut.pipe.st[i],dut.pipe.tg[i],dut.pipe.sp[i],dut.pipe.v[i]};
    end
endmodule
