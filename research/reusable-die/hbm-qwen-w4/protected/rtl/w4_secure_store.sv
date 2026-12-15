// Required foundry/package hard macro contract. NO behavioral default.
// Unresolved for silicon until the macro and physical trust boundary are
// qualified. The product must not expose these nets as host or scan pins.
(* blackbox *) module w4_secure_store(
    input wire clk,por_n,take,
    output wire sealed,debug_closed,epoch_ok,health_ok,sample_valid,
    output wire [15:0] boot_epoch,
    output wire [255:0] sample,master,authority,
    output wire [127:0] device_id,
    output wire [1023:0] pages
);
endmodule
