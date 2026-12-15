// Internal, fixed-shape Qwen3-8B arithmetic. No application port.
// A chunk is 64 little-endian 16-bit elements. The receive path authenticates
// every vector before asserting wr_en. Indices address chunks, not bytes.
// Bank 0 gather (64 or 192); 1 layer norm (64); 2 Q norm (2); 3 K norm (2);
// 4 interleaved rotary cos/sin pairs (2). No simultaneous write/start.
//   op 0 seed residual + normalize + quantize       ->  64 A16 chunks
//      1 residual add + normalize + quantize        ->  64 A16 chunks
//      2 quantize attention gather                  ->  64 A16 chunks
//      3 quantize FFN gather                        -> 192 A16 chunks
//      4 QKV + Q/K head norms and rotary           ->  24 BF16 chunks
//      5 O                                         ->  16 BF16 chunks
//      6 gate and up followed by SiLU(gate)*up     ->  48 BF16 chunks
//      7 down                                      ->  16 BF16 chunks
//      8 vocabulary shard (37,984 of 38,016 rows)  -> winner outputs
// Projection commands consume the preceding quantizer's factor. Submit 128
// rows together on rows_valid && rows_ready. The final 32 head lanes are
// padding. Read only after done, while idle. Tie rd_residual low in the die.
// The parent holds clear for at least 4096 clocks during each erase.
module q533_vector #(parameter SILU_FILE="silu-bf16.hex") (
    input logic clk, rst_n, clear, permit, start,
    input logic [1:0] rank_id,
    input logic [3:0] op,
    output logic done, busy, fault,
    // Internal die connection only. Tap the exact BF16 octets written
    // into the O, gate/up and down result array, in ordinal order.
    output wire octet_valid,
    output wire [8:0] octet_index,
    output wire [127:0] octet_data,
    input logic wr_en,
    input logic [2:0] wr_bank,
    input logic [7:0] wr_idx,
    input logic [1023:0] wr_data,
    input logic rows_valid,
    output logic rows_ready,
    input logic [5119:0] row_sums,
    input logic [4095:0] row_scales,
    input logic [7:0] rd_idx,
    input logic rd_residual,
    output logic [1023:0] rd_data,
    output logic [17:0] winner_token,
    output logic [15:0] winner_score
);
    import qwen_vocabulary_order::*;
    localparam logic [3:0] EMBED=0, RESNORM=1, QUANT4K=2, QUANT12K=3,
        QKV=4, O=5, GATEUP=6, DOWN=7, HEAD=8;
    typedef enum logic [3:0] {IDLE, NSTART, NORM, MAXIMUM, DIVIDE, WAIT_SCALE,
        CODES, DRAIN, ROWS, QSTART, HEADNORM, ROTATE, FAILED} state_t;
    state_t state;
    wire live=rst_n && permit && !clear;
    logic [3:0] cmd, source;
    logic factor_valid, residual_valid, result_valid, complete;
    logic [31:0] factor;
    logic [1:0] rank_q;
    logic [7:0] chunks;
    logic [1023:0] gather[0:191], norm[0:63], qnorm[0:1], knorm[0:1], rot[0:1];
    logic [1023:0] residual[0:63], normalized[0:63], codes[0:191], rows[0:47];
    logic [127:0] gate[0:511], head[0:15], head_b[0:15];
    // Each of five pairs has a private four-chunk rotation buffer. Raw
    // scaled rows are only written by the projection path, so receipt of
    // later rows never competes with publishing an earlier pair.
    logic [1023:0] rotated[0:19];
    logic [191:0] vg;
    logic [63:0] vn;
    logic [1:0] vq,vk,vr;
    wire [5:0] ri=rd_idx[5:0];
    wire idle=live && state==IDLE;
    assign fault=live && state==FAILED;
    assign busy=live && state!=IDLE;
    assign done=idle && complete;
    always_comb begin
        rd_data=0;
        if(idle && result_valid) begin
            if(rd_residual) begin
                if(residual_valid && cmd<=RESNORM && rd_idx<64) rd_data=residual[ri];
            end else if(rd_idx<chunks) begin
                if(cmd==QKV && rd_idx<20) rd_data=rotated[rd_idx[4:0]];
                else rd_data=cmd<=QUANT12K ? codes[rd_idx] : rows[ri];
            end
        end
    end

    logic legal_write, legal_cmd;
    always_comb begin
        case(wr_bank)
            0: legal_write=wr_idx<192 && !vg[wr_idx];
            1: legal_write=wr_idx<64 && !vn[wr_idx[5:0]];
            2: legal_write=wr_idx<2 && !vq[wr_idx[0]];
            3: legal_write=wr_idx<2 && !vk[wr_idx[0]];
            4: legal_write=wr_idx<2 && !vr[wr_idx[0]];
            default: legal_write=0;
        endcase
        case(op)
            EMBED:    legal_cmd=(&vg[63:0]) && (&vn);
            RESNORM:  legal_cmd=(&vg[63:0]) && (&vn) && residual_valid;
            QUANT4K:  legal_cmd=&vg[63:0];
            QUANT12K: legal_cmd=&vg;
            QKV:      legal_cmd=factor_valid && source<=RESNORM && (&vq) && (&vk) && (&vr);
            O:        legal_cmd=factor_valid && source==QUANT4K;
            GATEUP:   legal_cmd=factor_valid && source==RESNORM;
            DOWN:     legal_cmd=factor_valid && source==QUANT12K;
            HEAD:     legal_cmd=factor_valid && source==RESNORM;
            default:  legal_cmd=0;
        endcase
    end

    // Head norm uses the same unit as hidden norm. Consume the eight local
    // query heads followed by the two key heads. V never passes through it.
    logic [3:0] h;
    wire [8:0] ni, res_no, norm_no;
    wire [127:0] res_value, norm_value;
    wire res_v, norm_v, norm_fault;
    wire is_head=state==QSTART || state==HEADNORM;
    wire [5:0] local_chunk={1'b0,h,ni[3]};
    wire [1023:0] head_weight=h<8 ? qnorm[ni[3]] : knorm[ni[3]];
    wire [1023:0] nx=is_head ? rows[local_chunk] : gather[{2'd0,ni[8:3]}];
    wire [1023:0] nw=is_head ? head_weight : norm[ni[8:3]];
    wire lower_valid;
    wire [32:0] lower_inverse;
    q533_norm rms(.sync_upper(1'b0),.upper_valid(1'b0),.upper_inverse(33'd0),
        .lower_valid,.lower_inverse,.clk,.live,.start(state==NSTART || state==QSTART),
        .head(is_head),.add_residual(cmd==RESNORM),.index(ni),
        .x(nx[128*ni[2:0]+:128]),.weight(nw[128*ni[2:0]+:128]),
        .residual(residual[ni[8:3]][128*ni[2:0]+:128]),
        .res_valid(res_v),.res_idx(res_no),.res_data(res_value),
        .out_valid(norm_v),.out_idx(norm_no),.out_data(norm_value),.fault(norm_fault));

    // h is even and the Q/Q or K/K pair therefore shares a weight vector.
    // A pair may launch only after all 32 octets are committed. The primary
    // and second RMS units complete together on the fixed head schedule.
    wire [8:0] ni_b,norm_no_b;
    wire [127:0] norm_value_b;
    wire norm_v_b,norm_fault_b;
    wire [5:0] next_chunk={1'b0,h+4'd1,ni_b[3]};
    // While the lower 2048 elements scale, the upper 2048 are read
    // from the completed residual. No second sum or inverse is computed.
    wire [5:0] upper_chunk={1'b1,ni[7:3]};
    wire [1023:0] nx_b=is_head ? rows[next_chunk] : residual[upper_chunk];
    wire [1023:0] nw_b=is_head ? head_weight : norm[upper_chunk];
    wire [2:0] upper_lane=is_head ? ni_b[2:0] : ni[2:0];
    q533_norm rms_b(.sync_upper(state==NSTART),.upper_valid(lower_valid),
        .upper_inverse(lower_inverse),.lower_valid(),.lower_inverse(),.clk,.live,.start(state==QSTART),.head(1'b1),.add_residual(1'b0),
        .index(ni_b),.x(nx_b[128*upper_lane+:128]),
        .weight(nw_b[128*upper_lane+:128]),.residual(128'b0),
        .res_valid(),.res_idx(),.res_data(),.out_valid(norm_v_b),.out_idx(norm_no_b),
        .out_data(norm_value_b),.fault(norm_fault_b));
    wire bad_pair=norm_fault_b ||
                   (state==NORM && (norm_v!=norm_v_b ||
                    (norm_v && (norm_no!=norm_no_b || norm_no[8])))) || (is_head && (h[0] || h>8 || ni!=ni_b ||
                   norm_v!=norm_v_b || (norm_v && norm_no!=norm_no_b)));

    logic [3:0] pair_issue;
    logic [2:0] pair_done;
    wire [15:0] rot_ready,rot_valid,rot_err;
    wire [127:0] low,high,low_b,high_b;
    wire rotate_in=state==ROTATE && pair_issue<8 && (&rot_ready);
    wire rotate_out=state==ROTATE && (&rot_valid);
    wire [255:0] coeff=rot[pair_issue[2]][256*pair_issue[1:0]+:256];
    for(genvar i=0;i<8;i++) begin: rotary
        qwen_rotary_pair pair(.clk,.rst_n(live),.clear(1'b0),
            .in_valid(rotate_in),.in_ready(rot_ready[i]),
            .low_value(head[{1'b0,pair_issue[2:0]}][16*i+:16]),
            .high_value(head[{1'b1,pair_issue[2:0]}][16*i+:16]),
            .cosine(coeff[32*i+:16]),.sine(coeff[32*i+16+:16]),
            .out_valid(rot_valid[i]),.out_ready(rotate_out),
            .low_result(low[16*i+:16]),.high_result(high[16*i+:16]),.out_error(rot_err[i]));
        qwen_rotary_pair pair_b(.clk,.rst_n(live),.clear(1'b0),
            .in_valid(rotate_in),.in_ready(rot_ready[i+8]),
            .low_value(head_b[{1'b0,pair_issue[2:0]}][16*i+:16]),
            .high_value(head_b[{1'b1,pair_issue[2:0]}][16*i+:16]),
            .cosine(coeff[32*i+:16]),.sine(coeff[32*i+16+:16]),
            .out_valid(rot_valid[i+8]),.out_ready(rotate_out),
            .low_result(low_b[16*i+:16]),.high_result(high_b[16*i+:16]),.out_error(rot_err[i+8]));
    end

    // Fold each accepted gather write or pair of normalized octets
    // into the peak. Keep a separate maximum for the short gather so
    // unused high chunks cannot affect its scale or finite check.
    wire gather_in=idle && !start && wr_en && legal_write && wr_bank==0;
    wire norm_in=state==NORM && norm_v && norm_v_b;
    wire [1023:0] scan_data=gather_in ? wr_data :
                            norm_in ? {768'b0,norm_value_b,norm_value} : '0;
    wire [14:0] peaks[1:127];
    logic [14:0] partial_peak[0:7];
    logic pending_peak, include_low;
    logic [14:0] low_peak, all_peak, peak;
    wire [14:0] selected_peak=cmd==QUANT12K ? all_peak : low_peak;
    wire choose_peak=state==MAXIMUM && !pending_peak;
    for(genvar i=0;i<64;i++) begin: leaves
        assign peaks[64+i]=scan_data[16*i+:15];
    end
    for(genvar i=1;i<64;i++) begin: tree
        if(i>=8 && i<16) begin
            always_ff @(posedge clk) begin
                if(!live) partial_peak[i-8]<=0;
                else partial_peak[i-8]<=peaks[2*i]>peaks[2*i+1] ? peaks[2*i] : peaks[2*i+1];
            end
            assign peaks[i]=partial_peak[i-8];
        end else assign peaks[i]=peaks[2*i]>peaks[2*i+1] ? peaks[2*i] : peaks[2*i+1];
    end
    always_ff @(posedge clk) begin
        if(!live || state==NSTART || choose_peak) begin
            pending_peak<=0; include_low<=0; low_peak<=0; all_peak<=0;
        end else begin
            pending_peak<=gather_in || norm_in;
            include_low<=norm_in || (gather_in && wr_idx<64);
            if(pending_peak && peaks[1]>all_peak) all_peak<=peaks[1];
            if(pending_peak && include_low && peaks[1]>low_peak) low_peak<=peaks[1];
        end
    end
    wire [31:0] scale;
    wire div_done, div_fault;
    q533_div find_scale(.clk,.live,.start(state==DIVIDE),.sqrt(1'b0),
        .a(peak==0 ? 32'h46fffe00 : {1'b0,peak,16'b0}),.b(32'h46fffe00),
        .value(scale),.done(div_done),.fault(div_fault));

    logic [7:0] issue, retire;
    wire [1023:0] code_input=cmd<=RESNORM ? normalized[issue[5:0]] : gather[issue];
    wire [63:0] code_valid;
    wire [1023:0] code_output;
    for(genvar i=0;i<64;i++) begin: quant
        qwen_exact_activation_pipeline pipe(.clk,.rst_n(live),.clear(state!=CODES && state!=DRAIN),
            .in_valid(state==CODES),.activation(code_input[16*i+:16]),.vector_scale(factor),
            .out_valid(code_valid[i]),.code(code_output[16*i+:16]));
    end

    // A single 128-row projection burst drains into eight scaler lanes in
    // 16 clocks. A new burst may replace the buffer on its final read.
    logic [8:0] accepted, target;
    logic [4:0] queued;
    logic [12:0] scaled;
    logic [5119:0] sums;
    logic [4095:0] scales;
    wire [7:0] scale_valid,scale_ready,scale_err;
    wire [127:0] sf;
    wire row_mode=state==ROWS || (cmd==QKV && (is_head || state==ROTATE));
    wire take=row_mode && queued!=0;
    wire padding=cmd==HEAD && accepted==297 && queued<=4;
    assign rows_ready=live && row_mode && accepted<target && queued<=1;
    wire enqueue=rows_ready && rows_valid;
    wire scaled_out=row_mode && (&scale_valid);
    wire last_scaled=scaled_out && scaled+1'b1=={target,4'b0};
    for(genvar i=0;i<8;i++) begin: scale_lane
        qwen_projection_scale convert(.clk,.rst_n(live),.clear(!row_mode),
            .in_valid(take),.in_ready(scale_ready[i]),.integer_sum(sums[40*i+:40]),
            .row_scale(padding ? 32'h3f800000 : scales[32*i+:32]),.vector_scale(factor),
            .out_valid(scale_valid[i]),.out_ready(1'b1),.result(sf[16*i+:16]),.out_error(scale_err[i]));
    end

    // The 24 gate bursts precede the 24 up bursts. Cache SiLU(gate) in
    // octets. Each up result consumes exactly one matching octet.
    logic [8:0] produced;
    wire [127:0] gate_in=gate[scaled[8:0]-9'd384];
    wire [127:0] product;
    wire [7:0] product_valid,product_ready,product_error;
    wire gate_mode=state==ROWS && cmd==GATEUP;
    wire gate_issue=scaled_out && gate_mode && scaled<384;
    wire up_issue=scaled_out && gate_mode && scaled>=384;
    wire prod_out=gate_mode && (&product_valid);
    assign octet_valid=live && (prod_out || (scaled_out && (cmd==O || cmd==DOWN)));
    assign octet_index=prod_out ? produced : scaled[8:0];
    assign octet_data=prod_out ? product : sf;
    wire [127:0] lut_data;
    logic lut_valid;
    logic [8:0] lut_idx;
    for(genvar i=0;i<8;i++) begin: gates
        (* rom_style="block" *) logic [15:0] lut[0:65535];
        initial $readmemh(SILU_FILE,lut);
        logic [15:0] sample;
        always_ff @(posedge clk) begin
            if(!live) sample<=0;
            else if(gate_issue) sample<=lut[sf[16*i+:16]];
        end
        assign lut_data[16*i+:16]=sample;
        qwen_bf16_elementwise multiply(.clk,.rst_n(live),.clear(!gate_mode),
            .in_valid(up_issue),.in_ready(product_ready[i]),.multiply(1'b1),
            .a(gate_in[16*i+:16]),.b(sf[16*i+:16]),.out_valid(product_valid[i]),
            .out_ready(1'b1),.result(product[16*i+:16]),.out_error(product_error[i]));
    end

    // Compare scores *after* BF16 rounding, break ties by smallest global
    // token ID and suppress all 32 padding lanes in the final burst.
    candidate_t choices[1:15], winner;
    wire [17:0] first=18'(rank_q)*18'd37984+{2'b0,scaled,3'b0};
    for(genvar i=0;i<8;i++) begin: candidates
        assign choices[8+i].score=sf[16*i+:16];
        assign choices[8+i].token=first+18'(i);
    end
    for(genvar i=1;i<8;i++) begin: winners
        assign choices[i]=better(choices[2*i],choices[2*i+1]);
    end
    wire won=idle && result_valid && cmd==HEAD;
    assign winner_token=won ? winner.token : '0;
    assign winner_score=won ? winner.score : '0;

    // All memories share a continuous sweep on clear, reset or permit loss.
    wire [8:0] wipe;
    qwen_zeroize_sweep #(.DEPTH(512)) sweep(.clk,.wipe(!live),.sweep_write(),.sweep_address(wipe));
    always_ff @(posedge clk) begin
        if(!live) begin
            if(wipe<192) begin gather[wipe[7:0]]<=0; codes[wipe[7:0]]<=0; end
            if(wipe<64) begin
                residual[wipe[5:0]]<=0; normalized[wipe[5:0]]<=0; norm[wipe[5:0]]<=0;
            end
            if(wipe<48) rows[wipe[5:0]]<=0;
            if(wipe<16) begin head[wipe[3:0]]<=0; head_b[wipe[3:0]]<=0; end
            if(wipe<20) rotated[wipe[4:0]]<=0;
            if(wipe<2) begin qnorm[wipe[0]]<=0; knorm[wipe[0]]<=0; rot[wipe[0]]<=0; end
            gate[wipe]<=0;
        end else begin
            if(idle && !start && wr_en && legal_write) begin
                case(wr_bank)
                    0:gather[wr_idx]<=wr_data;
                    1:norm[wr_idx[5:0]]<=wr_data;
                    2:qnorm[wr_idx[0]]<=wr_data;
                    3:knorm[wr_idx[0]]<=wr_data;
                    4:rot[wr_idx[0]]<=wr_data;
                    default:;
                endcase
            end
            if(state==NORM && res_v) residual[res_no[8:3]][128*res_no[2:0]+:128]<=res_value;
            if(norm_in && !bad_pair) begin
                normalized[{1'b0,norm_no[7:3]}][128*norm_no[2:0]+:128]<=norm_value;
                normalized[{1'b1,norm_no[7:3]}][128*norm_no[2:0]+:128]<=norm_value_b;
            end
            if(state==HEADNORM && norm_v && !bad_pair) begin
                head[norm_no[3:0]]<=norm_value;
                head_b[norm_no_b[3:0]]<=norm_value_b;
            end
            if(&code_valid) codes[retire]<=code_output;
            if(scaled_out && (cmd==QKV || cmd==O || cmd==DOWN))
                rows[scaled[8:3]][128*scaled[2:0]+:128]<=sf;
            if(rotate_out) begin
                rotated[{h[3:1],2'b00}][128*pair_done+:128]<=low;
                rotated[{h[3:1],2'b01}][128*pair_done+:128]<=high;
                rotated[{h[3:1],2'b10}][128*pair_done+:128]<=low_b;
                rotated[{h[3:1],2'b11}][128*pair_done+:128]<=high_b;
            end
            if(lut_valid) gate[lut_idx]<=lut_data;
            if(prod_out) rows[produced[8:3]][128*produced[2:0]+:128]<=product;
        end
    end
    wire illegal=(start && (!idle || wr_en || !legal_cmd)) ||
                 (wr_en && (!idle || !legal_write)) ||
                 (rows_valid && !row_mode);
    wire invalid=norm_fault || bad_pair || div_fault || (choose_peak && &selected_peak[14:7])
        || (take && (!(&scale_ready) || (padding && |sums[319:0])))
        || ((|scale_valid) && (!(&scale_valid) || |scale_err))
        || ((|product_valid) && (!(&product_valid) || |product_error))
        || ((|code_valid) && !(&code_valid))
        || (up_issue && !(&product_ready))
        || ((|rot_valid) && (!(&rot_valid) || |rot_err));

    always_ff @(posedge clk) begin
        if(!live) begin
            state<=IDLE; complete<=0; result_valid<=0;
            vg<=0; vn<=0; vq<=0; vk<=0; vr<=0;
            cmd<=0; source<=0; factor<=0; factor_valid<=0; residual_valid<=0;
            peak<=0; chunks<=0; issue<=0; retire<=0;
            sums<=0; scales<=0; queued<=0; accepted<=0; target<=0; scaled<=0;
            lut_idx<=0; lut_valid<=0; produced<=0;
            rank_q<=0; winner<='0; h<=0; pair_issue<=0; pair_done<=0;
        end else begin
            complete<=0;
            lut_valid<=gate_issue;
            if(gate_issue) lut_idx<=scaled[8:0];
            if(enqueue) begin
                sums<=row_sums; scales<=row_scales; queued<=16; accepted<=accepted+1'b1;
            end else if(take) begin
                sums<=sums>>320; scales<=scales>>256; queued<=queued-1'b1;
            end
            if(scaled_out) scaled<=scaled+1'b1;
            if(prod_out) produced<=produced+1'b1;
            if(scaled_out && cmd==HEAD && scaled<4748)
                winner<=scaled==0 ? choices[1] : better(winner,choices[1]);
            if(&code_valid) retire<=retire+1'b1;
            case(state)
                IDLE: begin
                    if(wr_en && legal_write) begin
                        case(wr_bank)
                            0: vg[wr_idx]<=1;
                            1: vn[wr_idx[5:0]]<=1;
                            2: vq[wr_idx[0]]<=1;
                            3: vk[wr_idx[0]]<=1;
                            4: vr[wr_idx[0]]<=1;
                            default:;
                        endcase
                    end
                    if(start && legal_cmd) begin
                        cmd<=op; rank_q<=rank_id; result_valid<=0; factor_valid<=0;
                        peak<=0; issue<=0; retire<=0; h<=0; winner<='0;
                        accepted<=0; queued<=0; scaled<=0; produced<=0;
                        if(op<=QUANT12K) begin
                            source<=op; vg<=0;
                            chunks<=op==QUANT12K ? 192 : 64;
                            if(op<=RESNORM) begin state<=NSTART; vn<=0; end
                            else state<=MAXIMUM;
                        end else begin
                            state<=ROWS;
                            case(op)
                                QKV: begin target<=12; chunks<=24; vq<=0; vk<=0; vr<=0; end
                                O,DOWN: begin target<=8; chunks<=16; end
                                GATEUP: begin target<=48; chunks<=48; end
                                HEAD: begin target<=297; chunks<=0; end
                                default: state<=FAILED;
                            endcase
                        end
                    end
                end
                NSTART: state<=NORM;
                NORM: if(norm_in && norm_no==255) begin
                    residual_valid<=1; state<=MAXIMUM;
                end
                MAXIMUM: if(!pending_peak) begin
                    peak<=selected_peak;
                    state<=DIVIDE;
                end
                DIVIDE: state<=WAIT_SCALE;
                WAIT_SCALE: if(div_done) begin factor<=scale; state<=CODES; end
                CODES: begin
                    if(issue+1'b1==chunks) state<=DRAIN;
                    else issue<=issue+1'b1;
                end
                DRAIN: if((&code_valid) && retire+1'b1==chunks) begin
                    factor_valid<=1; result_valid<=1; complete<=1; state<=IDLE;
                end
                ROWS: begin
                    if(cmd==QKV) begin
                        if(h<10 && scaled>=({5'b0,h,4'b0}+13'd32)) state<=QSTART;
                        else if(h==10 && scaled==192) begin
                            result_valid<=1; complete<=1; state<=IDLE;
                        end
                    end else if((last_scaled && cmd!=GATEUP) || (prod_out && produced==383)) begin
                        result_valid<=1; complete<=1; state<=IDLE;
                    end
                end
                QSTART: state<=HEADNORM;
                HEADNORM: if(norm_v && norm_no==15) begin
                    pair_issue<=0; pair_done<=0; state<=ROTATE;
                end
                ROTATE: begin
                    if(rotate_in) pair_issue<=pair_issue+1'b1;
                    if(rotate_out) begin
                        if(pair_done!=7) pair_done<=pair_done+1'b1;
                        else begin h<=h+4'd2; state<=ROWS; end
                    end
                end
                default: state<=FAILED;
            endcase
            if(illegal || invalid) begin
                state<=FAILED; complete<=0; result_valid<=0; factor_valid<=0;
            end
        end
    end
endmodule
