// Drive the link at one offered quartet per clock, including a full FIFO.
module q533_fabric_tb #(parameter integer LATENCY=300);
    logic clk=0, rst_n=0, clear=0;
    logic [3:0] tx_valid, tx_ready, rx_valid, rx_ready;
    logic [7:0] tx_dst;
    logic [10239:0] tx_data, rx_data;
    logic fault;
    q533_fabric #(.LATENCY(LATENCY)) dut(.*);
    integer birth[0:1199];
    integer sent=0, received=0, cycle=0, peak=0, dropped=0;
    function automatic [2559:0] payload(input integer ordinal, rank);
        for (integer i=0; i<80; i=i+1)
            payload[32*i +: 32]=32'h41a51375*(ordinal*320+80*rank+i+1);
    endfunction
    task automatic drive(input logic offer, take);
        integer delta, source;
        logic push, pop;
        begin
            delta=1+sent%3;
            for(integer i=0;i<4;i=i+1) begin
                tx_dst[2*i +: 2]=2'(i+delta);
                tx_data[2560*i +: 2560]=payload(sent,i);
            end
            tx_valid=offer ? 4'hf : 4'h7;
            rx_ready=take ? 4'hf : 4'he;
            push=offer && sent-received<72 && !clear;
            pop=take && received<sent && cycle-birth[received]>=LATENCY && !clear;
            #1;
            if(fault || tx_ready!=={4{push}} || rx_valid!=={4{pop}})
                $fatal(1,"handshake at %0d",cycle);
            if(pop) begin
                for(integer i=0;i<4;i=i+1) begin
                    source=(i+4-(1+received%3))%4;
                    if(rx_data[2560*i +: 2560]!==payload(received,source))
                        $fatal(1,"reorder at %0d rank %0d",cycle,i);
                end
                received=received+1;
            end else if(|rx_data) $fatal(1,"invalid data");
            if(push) begin birth[sent]=cycle; sent=sent+1; end
            if(clear) begin dropped=dropped+sent-received; received=sent; end
            if(sent-received>peak) peak=sent-received;
            #1 clk=1; #1 clk=0;
            cycle=cycle+1;
        end
    endtask
    initial begin
        #1 clk=1; #1 clk=0; rst_n=1;
        repeat(100) drive(1,0);
        clear=1; drive(1,1); clear=0;
        repeat(1050) drive(cycle%5!=0,cycle%4!=0);
        repeat(LATENCY+80) drive(0,1);
        if(peak!=72 || received!=sent || dropped!=72 || sent<270)
            $fatal(1,"coverage");
        $display("latency %0d peak %0d discarded %0d delivered %0d PASS",
                 LATENCY,peak,dropped,received-dropped);
        $finish;
    end
endmodule
