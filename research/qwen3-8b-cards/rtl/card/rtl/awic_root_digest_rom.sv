// FPGA/test backend for the build-time immutable top-level digest table.
// ASIC implementation MUST replace initialization with an immutable ROM/macro
// or equivalent fixed constants; uninitialized SRAM is not a security root.
module awic_root_digest_rom #(
    parameter integer ENTRIES=132,
    parameter FILE="root-block-digests.hex"
) (
    input wire clk,input wire [31:0] index,output reg [255:0] digest
);
    reg [255:0] contents [0:ENTRIES-1];
    initial $readmemh(FILE,contents);
    always @(posedge clk) digest<=index<32'(ENTRIES) ? contents[index] : 256'b0;
endmodule
