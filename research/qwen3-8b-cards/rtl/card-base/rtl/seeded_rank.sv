// Each vocabulary rank owns its own score store and immutable exponential ROM.
module seeded_rank #(
    parameter integer FIRST=0, ROWS=18976, parameter bit BOUND_RANK=0,
    parameter string EXP_TABLE="exp_neg_q30.memh"
)(
    input logic clk, rst_n, clear, permit, start, collect, take_best,
    input logic accepted, last, completed, input logic [2:0] bound_rank,
    input logic [17:0] first_row, input logic [127:0] scores,
    output logic best_valid, fault,
    output logic [17:0] best_token, output logic [15:0] best_score,
    input logic issue, scan_last, scan_init, choose,
    input logic [14:0] offset, input logic [15:0] global_max,
    input logic [1:0] temperature,
    input logic [47:0] rank_target, input logic chosen_rank,
    output logic scan_done, output logic [47:0] subtotal,
    output logic hit, output logic [17:0] selected
);
    localparam integer GROUPS=BOUND_RANK ? 2376 : ROWS/8;
    // Each die implements the same netlist. Binding chooses the local range.
    wire [17:0] range_first=BOUND_RANK ? 18'(32*(593*int'(bound_rank)+int'(bound_rank>>1))) : 18'(FIRST);
    wire [14:0] range_rows=BOUND_RANK ? (bound_rank[0] ? 15'd19008 : 15'd18976) : 15'(ROWS);
    logic [127:0] store[GROUPS];
    localparam integer COUNT_BITS=$clog2(GROUPS+1);
    logic [COUNT_BITS-1:0] count;
    wire [17:0] expected_row=range_first+(18'(count)<<3);
    wire order_error=accepted && (!collect || count>=range_rows[14:3] ||
        first_row!=expected_row || last!=(count==range_rows[14:3]-1'b1));
    logic winner_fault;
    assign fault=order_error || winner_fault;
    vocabulary_winner reduce(.clk,.rst_n,.clear,.permit,.start,.accepted,.last,.completed,
        .first_row,.scores,.valid(best_valid),.ready(take_best),.token(best_token),
        .score(best_score),.fault(winner_fault));
    always_ff @(posedge clk) begin
        if (!rst_n || clear || !permit || start) count<='0;
        else if (collect && accepted && !fault) begin
            store[count]<=scores;
            count<=count+1'b1;
        end
    end

    // Hold the 128-bit RAM output while the eight BF16 lanes are consumed.
    wire read_enable=issue && offset<range_rows && offset[2:0]==0;
    wire [11:0] read_address=offset[14:3];
    logic [127:0] read_group;
    logic [14:0] address_read,address_gap;
    logic read_valid, gap_valid, read_last, gap_last, read_real, gap_real;
    logic [15:0] score_word;
    assign score_word=read_group[16*address_read[2:0]+:16];
    logic [32:0] max_rec,word_rec,gap_rec;
    logic [31:0] gap_bits,gap_q;
    fNToRecFN #(8,24) encode_max({global_max,16'b0},max_rec);
    fNToRecFN #(8,24) encode_word({score_word,16'b0},word_rec);
    addRecFN #(8,24) subtract(.control('0),.subOp(1'b1),.a(max_rec),.b(word_rec),
        .roundingMode(3'b000),.out(gap_rec),.exceptionFlags());
    recFNToFN #(8,24) decode_gap(gap_rec,gap_bits);
    logic [12:0] index;
    logic [8:0] scaled_exp;
    logic [23:0] fraction;
    always_comb begin
        scaled_exp={1'b0,gap_q[30:23]}+(9'd10-{7'b0,temperature});
        fraction={1'b1,gap_q[22:0]};
        if (scaled_exp>=139) index=13'd4096;
        else if (scaled_exp<127) index='0;
        else index=13'(fraction>>(150-scaled_exp));
    end
    logic [31:0] table_q30[0:4096];
    initial $readmemh(EXP_TABLE,table_q30);
    logic mass_valid,mass_last;
    logic [31:0] mass;
    logic [14:0] address_mass;
    wire [47:0] next_total=subtotal+{16'b0,mass};
    always_ff @(posedge clk) begin
        if (!rst_n || clear || !permit || start || scan_init) begin
            read_valid<=0; gap_valid<=0; mass_valid<=0; scan_done<=0;
            subtotal<='0; hit<=0; selected<='0;
        end else begin
            read_valid<=issue; read_last<=scan_last; read_real<=offset<range_rows;
            address_read<=offset;
            if (read_enable) read_group<=store[read_address];
            gap_valid<=read_valid; gap_last<=read_last; gap_real<=read_real;
            address_gap<=address_read;
            if (read_valid) gap_q<=gap_bits;
            mass_valid<=gap_valid; mass_last<=gap_last; address_mass<=address_gap;
            if (gap_valid) mass<=gap_real && index<4096 ? table_q30[index] : 0;
            scan_done<=mass_valid && mass_last;
            if (mass_valid) begin
                subtotal<=next_total;
                if (choose && chosen_rank && subtotal<=rank_target && rank_target<next_total) begin
                    selected<=range_first+18'(address_mass);
                    hit<=1;
                end
            end
        end
    end
endmodule
