`timescale 1ns/1ps
`default_nettype none

// Reusable one-way asynchronous ready/valid FIFO.  Only Gray-coded pointers
// cross clock domains; payload storage is written in the source domain and
// sampled in the destination domain after the synchronized write pointer has
// made the entry visible.  DEPTH is exactly 2**ADDR_BITS.
module board1_async_fifo_gray #(
    parameter integer WIDTH = 8,
    parameter integer ADDR_BITS = 4,
    /* verilator lint_off UNUSEDPARAM */
    parameter RAM_STYLE = "distributed"
    /* verilator lint_on UNUSEDPARAM */
) (
    input  wire                 s_clk_i,
    input  wire                 s_reset_n_i,
    input  wire                 s_valid_i,
    output wire                 s_ready_o,
    input  wire [WIDTH-1:0]     s_data_i,
    input  wire                 s_abort_i,
    output wire                 s_full_o,
    output wire                 s_empty_o,
    output wire                 s_protocol_fault_o,

    input  wire                 m_clk_i,
    input  wire                 m_reset_n_i,
    output wire                 m_valid_o,
    input  wire                 m_ready_i,
    output wire [WIDTH-1:0]     m_data_o,
    output wire                 m_empty_o,
    output wire                 m_protocol_fault_o
);
    localparam integer DEPTH = (1 << ADDR_BITS);
    localparam integer PTR_W = ADDR_BITS + 1;

    (* nomem2reg, ram_style = RAM_STYLE *)
    logic [WIDTH-1:0] memory_q [0:DEPTH-1];

    logic [PTR_W-1:0] write_binary_q;
    logic [PTR_W-1:0] write_gray_q;
    logic write_full_q;
    logic [PTR_W-1:0] read_binary_q;
    logic [PTR_W-1:0] read_gray_q;

    (* async_reg = "true", syn_preserve = 1 *)
    logic [PTR_W-1:0] read_gray_sync1_q;
    (* async_reg = "true", syn_preserve = 1 *)
    logic [PTR_W-1:0] read_gray_sync2_q;
    (* async_reg = "true", syn_preserve = 1 *)
    logic [PTR_W-1:0] write_gray_sync1_q;
    (* async_reg = "true", syn_preserve = 1 *)
    logic [PTR_W-1:0] write_gray_sync2_q;

    logic [WIDTH-1:0] m_data_q;
    logic m_valid_q;
    logic source_fault_q;
    logic destination_fault_q;
    logic source_stalled_q;
    logic [WIDTH-1:0] source_stalled_data_q;

    wire source_push = s_valid_i && s_ready_o;
    wire destination_pop = m_valid_o && m_ready_i;
    wire [PTR_W-1:0] write_binary_next =
        write_binary_q + {{(PTR_W-1){1'b0}}, source_push};
    wire [PTR_W-1:0] write_gray_next =
        (write_binary_next >> 1) ^ write_binary_next;
    wire [PTR_W-1:0] full_compare_gray = {
        ~read_gray_sync2_q[PTR_W-1:PTR_W-2],
        read_gray_sync2_q[PTR_W-3:0]
    };
    wire [PTR_W-1:0] read_binary_after_pop =
        read_binary_q + {{(PTR_W-1){1'b0}}, 1'b1};
    wire [PTR_W-1:0] read_gray_after_pop =
        (read_binary_after_pop >> 1) ^ read_binary_after_pop;
    wire memory_not_empty = (read_gray_q != write_gray_sync2_q);
    wire next_row_visible =
        (read_gray_after_pop != write_gray_sync2_q);
    wire [ADDR_BITS-1:0] m_binary_next_address = destination_pop ?
        read_binary_after_pop[ADDR_BITS-1:0] :
        read_binary_q[ADDR_BITS-1:0];
    wire destination_prefetch =
        (!m_valid_q && memory_not_empty) ||
        (destination_pop && next_row_visible);

    assign s_ready_o = !write_full_q && !source_fault_q;
    assign s_full_o = write_full_q;
    assign s_empty_o = (write_gray_q == read_gray_sync2_q);
    assign s_protocol_fault_o = source_fault_q;
    // The asynchronous distributed-memory DO is terminated in a named
    // destination-domain register.  Gray synchronization makes a row visible
    // only after its source write has settled.  Empty->nonempty first captures
    // the current row; valid cannot be consumed until the following edge.  A
    // transfer prefetches the next row without creating another owner slot.
    assign m_valid_o = m_valid_q;
    assign m_data_o = m_data_q;
    assign m_empty_o = !m_valid_q && !memory_not_empty;
    assign m_protocol_fault_o = destination_fault_q;

    initial begin
        if (WIDTH < 1 || ADDR_BITS < 2)
            $fatal(1, "board1_async_fifo_gray requires WIDTH>=1 ADDR_BITS>=2");
    end

    // Pointer synchronizers.  Reset assertion is asynchronous in each domain;
    // the product wrapper supplies independently synchronized release.
    always_ff @(posedge s_clk_i or negedge s_reset_n_i) begin
        if (!s_reset_n_i) begin
            read_gray_sync1_q <= {PTR_W{1'b0}};
            read_gray_sync2_q <= {PTR_W{1'b0}};
        end else begin
            read_gray_sync1_q <= read_gray_q;
            read_gray_sync2_q <= read_gray_sync1_q;
        end
    end

    always_ff @(posedge m_clk_i or negedge m_reset_n_i) begin
        if (!m_reset_n_i) begin
            write_gray_sync1_q <= {PTR_W{1'b0}};
            write_gray_sync2_q <= {PTR_W{1'b0}};
        end else begin
            write_gray_sync1_q <= write_gray_q;
            write_gray_sync2_q <= write_gray_sync1_q;
        end
    end

    always_ff @(posedge s_clk_i or negedge s_reset_n_i) begin
        if (!s_reset_n_i) begin
            write_binary_q <= {PTR_W{1'b0}};
            write_gray_q <= {PTR_W{1'b0}};
            write_full_q <= 1'b0;
        end else begin
            if (source_push) begin
                memory_q[write_binary_q[ADDR_BITS-1:0]] <= s_data_i;
                write_binary_q <= write_binary_next;
                write_gray_q <= write_gray_next;
            end
            write_full_q <= (write_gray_next == full_compare_gray);
        end
    end

    // The read pointer advances only on a downstream handshake.  The output
    // register is a copy of the row still owned by that pointer, not an extra
    // slot, so WIDTH/DEPTH retain their literal meaning.
    always_ff @(posedge m_clk_i or negedge m_reset_n_i) begin
        if (!m_reset_n_i) begin
            read_binary_q <= {PTR_W{1'b0}};
            read_gray_q <= {PTR_W{1'b0}};
            m_data_q <= {WIDTH{1'b0}};
            m_valid_q <= 1'b0;
        end else begin
            if (destination_prefetch)
                m_data_q <= memory_q[m_binary_next_address];
            if (!m_valid_q) begin
                if (memory_not_empty)
                    m_valid_q <= 1'b1;
            end else if (destination_pop) begin
                read_binary_q <= read_binary_after_pop;
                read_gray_q <= read_gray_after_pop;
                m_valid_q <= next_row_visible;
            end
        end
    end

    // A source that raises valid must hold valid and payload until accepted.
    // Violating that private contract fails this FIFO closed to new writes;
    // already accepted entries remain drainable from the destination side.
    always_ff @(posedge s_clk_i or negedge s_reset_n_i) begin
        if (!s_reset_n_i) begin
            source_fault_q <= 1'b0;
            source_stalled_q <= 1'b0;
            source_stalled_data_q <= {WIDTH{1'b0}};
        end else begin
            if (s_abort_i) begin
                source_stalled_q <= 1'b0;
            end else begin
                if (source_stalled_q &&
                    (!s_valid_i || s_data_i != source_stalled_data_q))
                    source_fault_q <= 1'b1;
                source_stalled_q <= s_valid_i && !s_ready_o;
                if (s_valid_i && !s_ready_o && !source_stalled_q)
                    source_stalled_data_q <= s_data_i;
            end
`ifndef SYNTHESIS
`ifndef FORMAL
            // Four-state checks are simulation-only.  A two-state formal
            // engine cannot represent X/Z and may otherwise lower
            // $isunknown() to an unconstrained value.
            if ($isunknown(s_abort_i) ||
                (!s_abort_i && ($isunknown(s_valid_i) ||
                 ((s_valid_i === 1'b1) && $isunknown(s_data_i)))))
                source_fault_q <= 1'b1;
`endif
`endif
        end
    end

    always_ff @(posedge m_clk_i or negedge m_reset_n_i) begin
        if (!m_reset_n_i) begin
            destination_fault_q <= 1'b0;
        end else begin
`ifndef SYNTHESIS
`ifndef FORMAL
            if ($isunknown(m_ready_i))
                destination_fault_q <= 1'b1;
`endif
`endif
        end
    end

`ifdef FORMAL
    logic s_formal_past_valid;
    logic m_formal_past_valid;
    always_ff @(posedge s_clk_i) begin
        s_formal_past_valid <= 1'b1;
        if (s_formal_past_valid && s_reset_n_i && $past(s_reset_n_i)) begin
            assert ($onehot0(write_gray_q ^ $past(write_gray_q)));
            if ($past(write_full_q))
                assert (write_binary_q == $past(write_binary_q));
            if ($past(source_fault_q))
                assert (source_fault_q);
        end
    end
    always_ff @(posedge m_clk_i) begin
        m_formal_past_valid <= 1'b1;
        if (m_formal_past_valid && m_reset_n_i && $past(m_reset_n_i)) begin
            assert ($onehot0(read_gray_q ^ $past(read_gray_q)));
            if ($past(!m_valid_q && memory_not_empty))
                assert (m_valid_q);
            if ($past(m_valid_o && !m_ready_i)) begin
                assert (m_valid_o);
                assert (m_data_o == $past(m_data_o));
            end
            if ($past(destination_fault_q))
                assert (destination_fault_q);
        end
    end
`endif
endmodule

`default_nettype wire
