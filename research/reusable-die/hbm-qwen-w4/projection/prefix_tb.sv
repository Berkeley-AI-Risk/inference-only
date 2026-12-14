// The reader must not expose a stale word between banks or across runs.
module prefix_tb;
    reg clk=0, rst_n=0, live=1, bank=0, act_we=0, act_bank=0, act_loaded=0, retire=0;
    reg [15:0] length=64, chunk=0;
    reg [9:0] act_addr=0;
    wire accept, ready, fault;
    activation_prefix dut(.*);
    integer n,i,j,tests=0,bad=0,writes=0;
    task automatic tick;
        begin
            #1; clk=1; #1; clk=0; #1;
        end
    endtask
    task automatic reset;
        begin
            rst_n=0; act_we=0; act_loaded=0; retire=0;
            live=1; bank=0; act_bank=0; act_addr=0; chunk=0; length=64;
            tick(); rst_n=1; #1;
            if(fault || ready || accept) $fatal(1,"reset");
        end
    endtask
    task automatic push(input integer address);
        begin
            act_we=1; act_addr=address; act_bank=bank; act_loaded=(address+1==length);
            chunk=address; #1;
            if(ready || !accept || fault) $fatal(1,"same-clock forwarding");
            if(address!=0) begin
                chunk=address-1; #1;
                if(!ready) $fatal(1,"prior word unavailable");
            end
            tick(); writes=writes+1;
            act_we=0; act_loaded=0; chunk=address; #1;
            if(!ready || fault) $fatal(1,"committed word unavailable");
        end
    endtask
    task automatic reject;
        begin
            #1;
            if(accept || ready) $fatal(1,"bad command leaked through");
            tick(); act_loaded=0; act_we=0; chunk=0;
            tick();
            if(!fault || accept || ready) $fatal(1,"fault not sticky");
            bad=bad+1;
            reset();
        end
    endtask
    initial begin
        reset();
        for(n=0;n<4;n=n+1) begin
            bank=n[0];
            case(n)
                0:length=64;
                1:length=192;
                2:length=1;
                default:length=1024;
            endcase
            for(i=0;i<length;i=i+1) begin
                chunk=i;
                for(j=0;j<=i%5;j=j+1) begin
                    tick();
                    if(ready || accept || fault) $fatal(1,"stall");
                    tests=tests+1;
                end
                push(i);
            end
            for(i=length-1;i>=0;i=i-1) begin
                chunk=i; tick();
                if(!ready || fault) $fatal(1,"reread");
            end
            retire=1; tick(); retire=0; #1;
            if(ready || fault) $fatal(1,"stale bank");
        end
        reset(); push(0); reset();       // partial segment reset
        act_we=1; act_addr=1; reject();  // skip
        push(0); act_we=1; reject();     // duplicate
        act_we=1; act_bank=1; reject();
        act_we=1; act_loaded=1; reject();
        act_loaded=1; reject();
        length=1; act_we=1; reject();    // missing end marker
        live=0; act_we=1; reject();
        length=0; act_we=1; reject();
        length=1025; act_we=1; reject();
        length=1; push(0); act_we=1; act_addr=1; reject();
        $display("PASS writes %0d stalls %0d malformed %0d",writes,tests,bad);
        $finish;
    end
endmodule
