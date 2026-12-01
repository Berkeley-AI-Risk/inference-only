module cut_pin_tb;
import "DPI-C" function void host_sync(input bit [3807:0] pins_in, output bit [1109:0] pins_out, output bit [0:0] probe);
import "DPI-C" function void host_edge(input bit [3807:0] pins_in);
import "DPI-C" function void host_report();
logic [0:0] rank_clk;
logic [0:0] rank_live;
logic [0:0] rank_reset_n;
logic [0:0] weight_key_valid;
logic [0:0] local_bind;
logic [0:0] local_start;
logic [255:0] private_weight_keys;
logic [255:0] kv_entropy_seed_emulation;
logic [255:0] peer_key;
logic [31:0] generation;
logic [17:0] active_token;
logic [0:0] active_prefix;
logic [63:0] draw_word;
logic [1:0] draw_temperature;
logic [56:0] commit_tag;
logic [0:0] prefix_take;
logic [0:0] embed_accept;
logic [0:0] stage_accept;
logic [0:0] token_take;
logic [1:0] tx_ready;
logic [1:0] rx_valid;
logic [511:0] rx_data;
logic [3:0] burst_ready;
logic [3:0] rsp_valid;
logic [3:0] rsp_last;
logic [3:0] rsp_error;
logic [3:0] phy_idle;
logic [7:0] rsp_id;
logic [2047:0] rsp_data;
logic [0:0] record_idle;
logic [0:0] cmd_ready;
logic [0:0] write_ready;
logic [0:0] ack_valid;
logic [0:0] ack_error;
logic [0:0] read_valid;
logic [0:0] read_last;
logic [0:0] read_error;
logic [255:0] read_data;
logic [0:0] ref_weight_key_ready;
logic [0:0] ref_rank_keyed;
logic [0:0] ref_ready_bind;
logic [0:0] ref_ready_start;
logic [0:0] ref_errors;
logic [0:0] ref_prefix_present;
logic [0:0] ref_embed_offer;
logic [0:0] ref_prepared;
logic [0:0] ref_token_present;
logic [56:0] ref_stage_tag;
logic [17:0] ref_choices;
logic [1:0] ref_tx_valid;
logic [1:0] ref_rx_ready;
logic [511:0] ref_tx_data;
logic [3:0] ref_burst_valid;
logic [3:0] ref_burst_metadata;
logic [3:0] ref_rsp_ready;
logic [7:0] ref_burst_id;
logic [191:0] ref_burst_address;
logic [0:0] ref_cmd_valid;
logic [0:0] ref_cmd_write;
logic [0:0] ref_write_valid;
logic [0:0] ref_write_last;
logic [0:0] ref_ack_ready;
logic [0:0] ref_read_ready;
logic [0:0] ref_abort_rank;
logic [34:0] ref_cmd_address;
logic [255:0] ref_write_data;
bit [0:0] probe_bits;  // probe-free image: no PROBE register
task init_inputs;
rank_clk='0;
rank_live='0;
rank_reset_n='0;
weight_key_valid='0;
local_bind='0;
local_start='0;
private_weight_keys='0;
kv_entropy_seed_emulation='0;
peer_key='0;
generation='0;
active_token='0;
active_prefix='0;
draw_word='0;
draw_temperature='0;
commit_tag='0;
prefix_take='0;
embed_accept='0;
stage_accept='0;
token_take='0;
tx_ready='0;
rx_valid='0;
rx_data='0;
burst_ready='0;
rsp_valid='0;
rsp_last='0;
rsp_error='0;
phy_idle='0;
rsp_id='0;
rsp_data='0;
record_idle='0;
cmd_ready='0;
write_ready='0;
ack_valid='0;
ack_error='0;
read_valid='0;
read_last='0;
read_error='0;
read_data='0;
endtask
task compare_all;
    bit [1109:0] pins;
    host_sync({read_data,read_error,read_last,read_valid,ack_error,ack_valid,write_ready,cmd_ready,record_idle,rsp_data,rsp_id,phy_idle,rsp_error,rsp_last,rsp_valid,burst_ready,rx_data,rx_valid,tx_ready,token_take,stage_accept,embed_accept,prefix_take,commit_tag,draw_temperature,draw_word,active_prefix,active_token,generation,peer_key,kv_entropy_seed_emulation,private_weight_keys,local_start,local_bind,weight_key_valid,rank_reset_n,rank_live,rank_clk}, pins, probe_bits);
    {ref_write_data,ref_cmd_address,ref_abort_rank,ref_read_ready,ref_ack_ready,ref_write_last,ref_write_valid,ref_cmd_write,ref_cmd_valid,ref_burst_address,ref_burst_id,ref_rsp_ready,ref_burst_metadata,ref_burst_valid,ref_tx_data,ref_rx_ready,ref_tx_valid,ref_choices,ref_stage_tag,ref_token_present,ref_prepared,ref_embed_offer,ref_prefix_present,ref_errors,ref_ready_start,ref_ready_bind,ref_rank_keyed,ref_weight_key_ready} = pins;
endtask
integer trace_fd;

integer edges=0, comparisons=0, waited=0, bank=0;
localparam int FX_SESSIONS=2;
localparam logic [255:0] fx [0:39] = '{256'h4c4b413101460010f197aac2d369e91b00000000000000000000000000000000,256'h76a87398502d8f84ded4e6269ca7f6e56fd16c27a5143767205e6557aba9d6b0,256'h3092f1de8269fed10b840d85cbe9765885e3156c05a80ba593c4223f3862bc29,256'h4da8c8507a81fed8a2ab0f5f5ae4847f914f1937f780cddd4e3be317cc1fd5af,256'h4c4b413101520010f197aac2d369e91b00000000000000000000000000000000,256'hac51e39b6979034fa4761f17b1644996e17f71a564462c38fc1e2913eec70b1c,256'h4c0d899ddaa89c1f7a863759d35dc9cc0a23464e74468e11ae8cf8b963dacf5a,256'h0b60aa014c01a34e4c5275feb23800002ad1c9d30449e37512e54ece3d869117,256'h4c4b413101460f1064d2817620aba71900000000000000000000000000000000,256'h6ac9033f6c9b755db7fdb9cba0e9aa51cdcb29f5bbc33f4a288d4c1fbf66879d,256'h2f5b7a5daaba59ffb5fc985129b8d3340af6302d5fc358f6e12db5eea3ce4770,256'h7081c1dd119be4101abe6e39923be00380a813a9b087a9acffae75482d50702a,256'h4c4b41310152011019196be088c43c6000000000000000000000000000000000,256'hcf3c54a9fa7b801e8560bfa9aa5eb133959c4ae24c84bfe7a1659da779f4370e,256'h2393c1a7bdc6f5b7ccdf7af2a3506a9baa280ef18f81572e2b49cf976bbab7db,256'h02e0119154100d2c04d837f32373586e082540c7616db4f15e328ce29297724b,256'h4949d82297e5025bcdfc4bce968fea0cf0f4d73557eb4a2f2d21d78b57f3ef86,256'h470363b04287d26ea35ef1edb4319b44bdac6e1e1e0dfa051463c9cfb714f8a3,256'hb762e96ca531d7bc0a276411840f92c007be06df1810457124e22e1306946d24,256'hf024dae8d2e0f80cb1c37a9394fbcee6047a04c44094d85ce672a507923c6d3a,256'h4c4b413101460010f197aac2d369e91b00000000000000000000000000000000,256'h670f73dc8fb4ec8985168762f97d23178dcd4d3afea07ba9c2b2cb23ae8fe9aa,256'h0783c474938a66fd27cac5b8e60c3c576c3dab74e6fbfeae4349bc75aa528e01,256'h7ba31b2f2f4fcc6e157710a4d9efaf9fb4e41a5176449c665ffcb97197d7ed8b,256'h4c4b413101520010f197aac2d369e91b00000000000000000000000000000000,256'h4f7c09f4b30b7ca332ac704de264c6daa38c273c7a99001cf5dc3b08f3895bad,256'h18a46b1c283c75b61e13af09b30cbad4699ece888792c0975325aacc3799930b,256'hab854997ea34b82bd60a42f550609fe51f2475fb3d578f4375bd118ebcbae50c,256'h4c4b413101460f1064d2817620aba71900000000000000000000000000000000,256'h81a6fe7735ad13aa0e18751ecfb4797d54cc45e015dd01345e2d8e125409563b,256'h6c6f5c4c46c2de89b829d55299832908727f39032f82278e067311697484fa22,256'h79b7ad90ee723d1186206f888061e5b116dd649dd1e9f372bb9f0290978625a1,256'h4c4b41310152011019196be088c43c6000000000000000000000000000000000,256'h660aab13f96e223b02c4e97e45788af1dc63cc95d60cadfa7b7cdb440af9205f,256'h3ea5a26d1046b81465ef2911ea8b50fc2e9d526d321185072885305962dbd104,256'hcca1abb4330047d089624e4efdb72914f727a71a7d4f61e175d74c4fbf530f42,256'h91972e22e09d31025ebce2c3387ca9d12ea97e64d3a1e7e603115f9a1ed6e224,256'he22006ae07b8876fa5ed36833c6c4d77ea6351442d073999475187bdb1a565ee,256'h0d716d6a528d6a5ff5f553e0453f4bbe2a3a1cfb8811aad070e732d8d926f19d,256'hb53168c21aa76139eec094cc1dac339cf39824029da1735fbf55efd42235805b};
integer sess=-1, emu_errors=0, link_flits=0, nb_flits=0, loop_start=0;
integer txn[2]='{0,0}, rxn[2]='{0,0}, txn_inc[2]='{0,0}, rxn_inc[2]='{0,0};
bit hold_confirm=0, frame_for_confirm=0, bind_seen=0;
integer bind_edge=0;

// ---- neighbour emulator (positions 1 and 7) ----
task link_pre_edge;
    tx_ready = ref_tx_valid;      // every offered flit is taken at the next rising edge
    for (int l=0;l<2;l++) begin
        txn_inc[l]=0; rxn_inc[l]=0;
        if (ref_tx_valid[l]) begin
            link_flits++;
            if (sess<0 || txn[l]>=4) begin emu_errors++; $display("EMU FAIL: unexpected die flit lane %0d", l); end
            else if (ref_tx_data[256*l+:256] !== fx[20*sess+4*l+txn[l]]) begin
                emu_errors++; $display("EMU FAIL: session %0d lane %0d flit %0d differs from the reference", sess, l, txn[l]); end
            txn_inc[l]=1;
        end
        if (rx_valid[l] && ref_rx_ready[l]) begin rxn_inc[l]=1; nb_flits++; end
    end
    bind_seen = local_bind && ref_ready_bind;
endtask
task link_post_edge;
    if (!rank_live) begin txn[0]=0; txn[1]=0; rxn[0]=0; rxn[1]=0; end
    else for (int l=0;l<2;l++) begin txn[l]+=txn_inc[l]; rxn[l]+=rxn_inc[l]; end
    if (bind_seen) begin sess++; txn[0]=0; txn[1]=0; rxn[0]=0; rxn[1]=0; bind_edge=edges; end
    for (int l=0;l<2;l++) begin
        rx_valid[l]=0; rx_data[256*l+:256]='0;
        // rx lane l carries the neighbour that hears die tx lane 1-l.
        if (rank_live && sess>=0 && sess<FX_SESSIONS) begin
            if (rxn[l]<3 && txn[1-l]>=1) begin rx_valid[l]=1; rx_data[256*l+:256]=fx[20*sess+8+4*l+rxn[l]]; end
            else if (rxn[l]==3 && txn[1-l]>=3 && !hold_confirm) begin
                rx_valid[l]=1;
                rx_data[256*l+:256]=(frame_for_confirm && l==1) ? {8'h44, 248'h5a5a_0102_0304} : fx[20*sess+8+4*l+3];
            end
        end
    end
endtask
reg [1:0] accepted_id;
task check_pins;
    comparisons=comparisons+1;
    compare_all(); $fdisplay(trace_fd,"%0d %h",comparisons,{ref_weight_key_ready,ref_rank_keyed,ref_ready_bind,ref_ready_start,ref_errors,ref_prefix_present,ref_embed_offer,ref_prepared,ref_token_present,ref_stage_tag,ref_choices,ref_tx_valid,ref_rx_ready,ref_tx_data,ref_burst_valid,ref_burst_metadata,ref_rsp_ready,ref_burst_id,ref_burst_address,ref_cmd_valid,ref_cmd_write,ref_write_valid,ref_write_last,ref_ack_ready,ref_read_ready,ref_abort_rank,ref_cmd_address,ref_write_data});
endtask
task tick;
    #1; check_pins(); link_pre_edge(); host_edge({read_data,read_error,read_last,read_valid,ack_error,ack_valid,write_ready,cmd_ready,record_idle,rsp_data,rsp_id,phy_idle,rsp_error,rsp_last,rsp_valid,burst_ready,rx_data,rx_valid,tx_ready,token_take,stage_accept,embed_accept,prefix_take,commit_tag,draw_temperature,draw_word,active_prefix,active_token,generation,peer_key,kv_entropy_seed_emulation,private_weight_keys,local_start,local_bind,weight_key_valid,rank_reset_n,rank_live,rank_clk}); rank_clk=1;
    #1; check_pins(); rank_clk=0; link_post_edge();
    #1; check_pins(); edges=edges+1;
endtask
task provision_and_bind;
    // Held valid from a withdrawn generation cannot load a fresh key.
    rank_live=0; weight_key_valid=1; repeat(3) tick();
    if (ref_rank_keyed) $fatal(1,"key remained live");
    rank_reset_n=1; rank_live=1; repeat(3) tick();
    if (ref_rank_keyed || ref_weight_key_ready) $fatal(1,"accepted stale key offer");
    weight_key_valid=0; waited=0;
    do begin tick(); waited++; end while (!ref_weight_key_ready && waited<6000);  // k3 (Z41): the key gate opens when the die has erased
    if (!ref_weight_key_ready) $fatal(1,"key receiver failed to offer");
    weight_key_valid=1; tick(); weight_key_valid=0;
    if (!ref_rank_keyed) $fatal(1,"missing provisioned key");
    waited=0;
    do begin tick(); waited++; end while (!ref_ready_bind && waited<6000);  // k2: the die's erase hold (4,097 clocks) precedes the bind offer
    if (!ref_ready_bind) $fatal(1,"binding offer missing");
    local_bind=1; tick(); local_bind=0;
    waited=0;
    do begin tick(); waited++; end while (!ref_ready_start && waited<400000);  // k3 (LKA1): both link handshakes, about 245.7 k clocks
    if (!ref_ready_start || ref_errors) $fatal(1,"start unavailable after bind");
endtask
initial begin
    trace_fd=$fopen("host-pins.hex","w"); if (!trace_fd) $fatal; init_inputs();
    phy_idle='1; record_idle=1; generation=65537;
    kv_entropy_seed_emulation=256'h58d8ff0f4783bf97eac09e89d4cdcc79c89cca5fd5436d07cf638311dd8038cd; private_weight_keys=256'h0123456789012345;
    peer_key=256'h94e98df747294849be579ae19dcbfb9a403d611bd9caa5012d67cf8813f7f320; draw_temperature=1; draw_word=13;
    provision_and_bind();
    active_token=9707; local_start=1; tick(); local_start=0;
    waited=0;
    do begin tick(); waited++; end while (ref_burst_valid==0 && waited<2000);
    if (ref_burst_valid==0 || ref_errors) $fatal(1,"no physical request after legal STEP");
    for (bank=0; bank<4 && !ref_burst_valid[bank]; bank=bank+1) begin end
    accepted_id=ref_burst_id[2*bank+:2];
    repeat(7) begin
        tick();
        if (!ref_burst_valid[bank] || accepted_id!=ref_burst_id[2*bank+:2]) $fatal(1,"stalled command lost");
    end
    burst_ready[bank]=1; tick(); burst_ready=0;
    rsp_id[2*bank+:2]=accepted_id; rsp_error[bank]=1; rsp_last[bank]=1; rsp_valid[bank]=1;
    repeat(8) tick();
    if (!ref_errors || ref_token_present) $fatal(1,"bad memory response escaped");
    // Withdraw between active target clock edges while a bad return is still held.
    rank_live=0; #1; check_pins();
    if (ref_rank_keyed || ref_token_present) $fatal(1,"withdrawal left output enabled");
    tick(); rsp_valid=0; rsp_error=0; rsp_last=0;
    generation++; provision_and_bind();
    active_token=151936; local_start=1; #1; check_pins();
    if (!ref_errors || ref_token_present) $fatal(1,"out-of-range token admitted");
    tick();
    if (emu_errors || sess!=1) $fatal(1,"neighbour emulator: %0d errors, %0d sessions",emu_errors,sess+1);
    $display("LINK %0d die flits, %0d neighbour flits, %0d sessions, emu_errors=%0d",link_flits,nb_flits,sess+1,emu_errors);
    $display("PASS %0d target rising edges, %0d phase comparisons; key withdrawal, two binds, stalled bank %0d burst, bad reply, invalid STEP",edges,comparisons,bank);
    host_report();
    $finish;
end

endmodule
