// Trusted package controller. The separate, point-to-point digest wires
// are outside the ciphertext fabric. No fabric data or addresses select a
// reference. Each rank supplies N local rows followed by 3N opened rows.
module w4_agree(
    input wire clk,live,abort_tx,
    input wire [3:0] start,done,valid,
    input wire [19:0] packets,
    input wire [1023:0] digest,
    output wire commit,fault
);
    reg [3:0] started,finished,full;
    reg [4:0] count[0:3],index[0:3];
    reg [1:0] delta[0:3];
    // Pad the address stride to 32 to avoid a multiplier on the read path.
    // Unused physical addresses are explicitly tied off below.
    wire [255:0] refs[0:127];
    reg [3:0] pending;
    wire [3:0] mismatch;
    reg failed;
    wire [3:0] invalid;
    for(genvar i=0;i<4;i++) begin : endpoint
        wire [4:0] n=packets[5*i+:5];
        wire [255:0] word=digest[256*i+:256];
        wire [1:0] source=2'(i)-delta[i];
        wire remote=delta[i]!=0;
        wire known=started[source] && count[source]==count[i] &&
                   (delta[source]!=0 || full[source] || index[source]>index[i]);
        wire [6:0] address={source,index[i]};
        reg [255:0] expected,reported;
        always @(posedge clk) begin
            pending[i]<=live && !failed && !abort_tx && valid[i] && remote;
            if(live && !failed && !abort_tx && valid[i] && remote) begin
                expected<=refs[address];reported<=word;
            end else begin expected<=0;reported<=0;end
        end
        assign mismatch[i]=pending[i] && expected!=reported;
        assign invalid[i]=(start[i] && (started[i] || !(n==1 || n==8 || n==24))) ||
            (done[i] && (!started[i] || finished[i])) ||
            (valid[i] && (!started[i] || full[i] || index[i]>=count[i] ||
             (remote && !known)));
        always @(posedge clk) begin
            if(!live || commit || abort_tx || failed) begin
                started[i]<=0;finished[i]<=0;full[i]<=0;
                count[i]<=0;index[i]<=0;delta[i]<=0;
            end else begin
                if(start[i]) begin started[i]<=1;count[i]<=n;end
                if(done[i]) finished[i]<=1;
                if(valid[i]) begin
                    if(index[i]+1'b1==count[i]) begin
                        index[i]<=0;
                        if(delta[i]==3) full[i]<=1;
                        else delta[i]<=delta[i]+1'b1;
                    end else index[i]<=index[i]+1'b1;
                end
            end
        end
        for(genvar j=0;j<24;j++) begin : row
            reg [255:0] saved;
            assign refs[32*i+j]=saved;
            always @(posedge clk) begin
                if(!live || abort_tx || failed) saved<=0;
                else if(valid[i] && !remote && index[i]==5'(j)) saved<=word;
            end
        end
        for(genvar k=24;k<32;k++) assign refs[32*i+k]=0;
    end
    assign fault=failed || (live && (abort_tx || (|invalid) || (|mismatch)));
    assign commit=live && !fault && !(|pending) && (&full) && (&finished);
    always @(posedge clk) begin
        if(!live) failed<=0;
        else if(abort_tx || (|invalid) || (|mismatch)) failed<=1;
    end
endmodule
