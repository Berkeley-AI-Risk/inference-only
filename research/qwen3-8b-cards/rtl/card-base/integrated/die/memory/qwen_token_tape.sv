// One serving tape. All memory addresses, bind generations and inputs to the
// numerical decoder originate here. CLEAR has priority over a held token.
module qwen_token_tape #(
    parameter integer CAPACITY=32768, VOCABULARY=151936,
    parameter bit SKIP_PREFIX_HEAD=1
)(
    input logic clk, rst_n, clear, permit,
    input logic command_valid, input logic [1:0] command,
    input logic [17:0] input_token, output logic command_ready, rejected,
    output logic result_valid, input logic result_ready,
    output logic [17:0] result_token, output logic done, fault,
    output logic session_clear, bind_valid, input logic bind_ready,
    output logic [31:0] bind_generation,
    output logic core_start, input logic core_start_ready,
    output logic [17:0] core_token,
    output logic prefix_only, input logic prefix_valid, output logic prefix_ready,
    input logic core_result_valid, output logic core_result_ready,
    input logic [17:0] core_result_token, input logic core_fault
);
    localparam logic [1:0] APPEND=0, STEP=1, CLEAR=2;
    localparam integer AW=$clog2(CAPACITY), CW=$clog2(CAPACITY+1);
    initial if(CAPACITY<2 || CAPACITY>32768 || VOCABULARY<2 || VOCABULARY>151936)
        $fatal(1,"unsupported Qwen tape dimensions");
    typedef enum logic [2:0] {UNBOUND, IDLE, FETCH, LAUNCH, RECEIVE, FAILED} state_t;
    state_t state;
    logic [17:0] tape [0:CAPACITY-1];
    logic [17:0] fetched;
    logic [CW-1:0] length_q, processed;
    logic [31:0] last_generation;
    logic rejected_q, done_q;
    wire clear_command=rst_n && !clear && command_valid && command==CLEAR;
    wire live=rst_n && permit && !clear && !clear_command;
    wire last_input=processed+1'b1==length_q;
    wire append_ok=input_token<18'(VOCABULARY) && length_q<CW'(CAPACITY-1);
    wire step_ok=processed<length_q && length_q<CW'(CAPACITY);
    wire expect_prefix=SKIP_PREFIX_HEAD && !last_input;
    wire bad_response=(core_result_valid && (state!=RECEIVE || expect_prefix || core_result_token>=18'(VOCABULARY))) ||
                      (prefix_valid && (state!=RECEIVE || !expect_prefix));
    wire exhausted=state==UNBOUND && (&last_generation);
    wire fail_now=core_fault || bad_response || exhausted;

    assign session_clear=clear || clear_command || state==FAILED;
    assign command_ready=rst_n && !clear && (clear_command || (permit && !fail_now && state==IDLE));
    assign fault=rst_n && !clear && !clear_command && (state==FAILED || (permit && fail_now));
    assign bind_valid=live && state==UNBOUND && !exhausted;
    assign bind_generation=bind_valid ? last_generation+1'b1 : '0;
    assign core_start=live && state==LAUNCH;
    assign prefix_only=core_start && expect_prefix;
    assign prefix_ready=live && !fail_now && state==RECEIVE && expect_prefix;
    assign core_token=core_start ? fetched : '0;
    assign result_valid=live && !fail_now && state==RECEIVE && last_input && core_result_valid;
    assign result_token=result_valid ? core_result_token : '0;
    assign core_result_ready=live && !fail_now && state==RECEIVE && !expect_prefix && (!last_input || result_ready);
    assign done=live && !fault && done_q;
    assign rejected=live && !fault && rejected_q;

    // Synchronous single-port tape storage. CLEAR drops the accessible range.
    // The compiler can infer a RAM without reset on its data pins.
    always_ff @(posedge clk) begin
        if(live && !fail_now) begin
            if(state==IDLE && command_valid && command==APPEND && append_ok)
                tape[length_q[AW-1:0]]<=input_token;
            else if(result_valid && result_ready)
                tape[length_q[AW-1:0]]<=core_result_token;
            else if(state==FETCH)
                fetched<=tape[processed[AW-1:0]];
        end
    end

    // The trusted platform supplies a new boot nonce on cold reset. Warm
    // cancellation retains the serial so an old tape cannot reuse its bind.
    always_ff @(posedge clk) begin
        if(!rst_n) last_generation<=0;
        else if(bind_valid && bind_ready) last_generation<=bind_generation;
        rejected_q<=0;
        done_q<=0;
        if(!rst_n || clear || clear_command) begin
            state<=UNBOUND; length_q<=0; processed<=0;
        end else if(state==FAILED) begin
            state<=FAILED;
        end else if(!permit) begin
            state<=UNBOUND; length_q<=0; processed<=0;
        end else if(fail_now) begin
            state<=FAILED; length_q<=0; processed<=0;
        end else case(state)
            UNBOUND: if(bind_ready) state<=IDLE;
            IDLE: if(command_valid) begin
                if(command==APPEND && append_ok) length_q<=length_q+1'b1;
                else if(command==STEP && step_ok) state<=FETCH;
                else rejected_q<=1;
            end
            FETCH: state<=LAUNCH;
            LAUNCH: if(core_start_ready) state<=RECEIVE;
            RECEIVE: if((core_result_valid && core_result_ready) || (prefix_valid && prefix_ready)) begin
                processed<=processed+1'b1;
                if(last_input) begin
                    length_q<=length_q+1'b1; state<=IDLE; done_q<=1;
                end else state<=FETCH;
            end
            default: state<=FAILED;
        endcase
    end
endmodule
