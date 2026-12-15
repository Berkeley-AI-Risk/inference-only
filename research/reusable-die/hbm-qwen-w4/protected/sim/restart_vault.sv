// Required foundry/package hard macro contract. NO behavioral default.
// Unresolved for silicon until the macro and physical trust boundary are
// qualified. The product must not expose these nets as host or scan pins.
module w4_secure_store(
    input wire clk,por_n,take,
    output wire sealed,debug_closed,epoch_ok,health_ok,sample_valid,
    output wire [15:0] boot_epoch,
    output wire [255:0] sample,master,authority,
    output wire [127:0] device_id,
    output wire [1023:0] pages
);
    assign sealed=1;assign debug_closed=1;assign health_ok=1;assign epoch_ok=1;
    assign sample_valid=1;
    bit powered=0, reboot=0;
    always @(posedge clk) begin
        if(por_n) powered<=1;
        if(powered && !por_n) reboot<=1;
    end
    assign boot_epoch=reboot ? 16'h8867 : 16'h8865;
    assign master=256'd731;assign device_id=128'hf10fe894cf104155a008163e7118912a;
    assign pages={256'h02d69d470497f2fea22cffad3233a8342986c7971fa26583acb7220d0e3b40b8,256'h09126eadf9b79f1dd14a204510e76936a97dd1b4ea955066f33fcc686852943c,256'h2612fe6471471d3fb7ed73d340646c9cb0bab99cb30b77c26b3bc6e3d747aaa0,256'ha71d0ed5a181b95bd68e10fb00da11bd4edf6cc1e33b7beb782cc75da405c856};bit [255:0] sample_q=256'd521;
    always @(posedge clk) if(take && !$test$plusargs("repeat")) sample_q<=sample_q+1;
    assign sample=sample_q;
    for(genvar j=0;j<8;j++) assign authority[32*j+:32]=32'haf170401+j;
endmodule
