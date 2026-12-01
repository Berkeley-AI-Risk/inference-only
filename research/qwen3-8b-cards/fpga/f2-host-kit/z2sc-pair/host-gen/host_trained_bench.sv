module cut_pin_tb;
import "DPI-C" function void host_sync(input bit [5883:0] pins_in, output bit [1320:0] pins_out, output bit [0:0] probe);
import "DPI-C" function void host_edge(input bit [5883:0] pins_in);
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
logic [7:0] burst_ready;
logic [7:0] rsp_valid;
logic [7:0] rsp_last;
logic [7:0] rsp_error;
logic [7:0] phy_idle;
logic [15:0] rsp_id;
logic [4095:0] rsp_data;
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
logic [7:0] ref_burst_valid;
logic [7:0] ref_burst_metadata;
logic [7:0] ref_rsp_ready;
logic [15:0] ref_burst_id;
logic [383:0] ref_burst_address;
logic [0:0] ref_cmd_valid;
logic [0:0] ref_cmd_write;
logic [0:0] ref_write_valid;
logic [0:0] ref_write_last;
logic [0:0] ref_ack_ready;
logic [0:0] ref_read_ready;
logic [0:0] ref_abort_rank;
logic [33:0] ref_cmd_address;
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
    bit [1320:0] pins;
    host_sync({read_data,read_error,read_last,read_valid,ack_error,ack_valid,write_ready,cmd_ready,record_idle,rsp_data,rsp_id,phy_idle,rsp_error,rsp_last,rsp_valid,burst_ready,rx_data,rx_valid,tx_ready,token_take,stage_accept,embed_accept,prefix_take,commit_tag,draw_temperature,draw_word,active_prefix,active_token,generation,peer_key,kv_entropy_seed_emulation,private_weight_keys,local_start,local_bind,weight_key_valid,rank_reset_n,rank_live,rank_clk}, pins, probe_bits);
    {ref_write_data,ref_cmd_address,ref_abort_rank,ref_read_ready,ref_ack_ready,ref_write_last,ref_write_valid,ref_cmd_write,ref_cmd_valid,ref_burst_address,ref_burst_id,ref_rsp_ready,ref_burst_metadata,ref_burst_valid,ref_tx_data,ref_rx_ready,ref_tx_valid,ref_choices,ref_stage_tag,ref_token_present,ref_prepared,ref_embed_offer,ref_prefix_present,ref_errors,ref_ready_start,ref_ready_bind,ref_rank_keyed,ref_weight_key_ready} = pins;
endtask
integer trace_fd;

integer edges=0, comparisons=0, waited=0, bank=0;
localparam int FX_SESSIONS=2;
localparam logic [255:0] fx [0:39] = '{256'h4c4b4131014600088055258e9b85a4b100000000000000000000000000000000,256'h43d911545e65ccba0ec15c42e87213d7d409f635406a0e67ff456a61519f9c3b,256'h7beb2a101df21b6dc5ffa55bb00e8f8a400693915b8c0f0269068f96b7727d9b,256'h3a2735c2688455c3aa280533b3e43a57037162eb3351c857dc90358e4a24656a,256'h4c4b4131015200088055258e9b85a4b100000000000000000000000000000000,256'hc00c67b02cdd6ab8755c4410281e03baac08713c857a853486e5d3a8ae343969,256'h592c498820ab1646316b4e34f3e76e4d0b6eacd6745145f73cba30d0945e94b9,256'h70a0ece57c0a4449933ed46e83dcba9dcfa955debf7be69b9da6644a650d4446,256'h4c4b413101460708ef23965a553a210c00000000000000000000000000000000,256'h9ada1e567aa0ebd83942ebe912136816a1516ea0f52fc4d783a0986c9ddaeebb,256'h77ad5aeab7686973da960eed259a9952d825595b7b6b3a2b917d353e8064b4dd,256'hcfcfe4f0747d5849175d53910881d57a4ff8dc223fed4b7f3291e41862ba34fa,256'h4c4b4131015201083232ccd74de9d06900000000000000000000000000000000,256'hcf3c54a9fa7b801e8560bfa9aa5eb133959c4ae24c84bfe7a1659da779f4370e,256'h2393c1a7bdc6f5b7ccdf7af2a3506a9baa280ef18f81572e2b49cf976bbab7db,256'h8091895ffa2c00b3901ff0c3fd9cb22a8ce7a17f7f9c0d7e5dc27010e63b0858,256'h380d72a1cf6932d458635aba3113c27e56b231afc4dac6e7778bed824c7eefe5,256'h9df6a9bc78c354f0348b4e8aec21f1be0df79e449bbe3ab78444ea2fa6512b38,256'h53f273cf2aaf3db91831eae3f25e891bf7097ad5ff3aef5e5956592f23d81cea,256'h80d4b6e909366a817112336ddf85a2dabeb078c59891fd1986c25a2a0ad9115e,256'h4c4b4131014600088055258e9b85a4b100000000000000000000000000000000,256'h15bcbd6fa1b632cdf56eaaf5dcf7084714d20701d25c870a5dd268511d14d4d9,256'h21e6699bbc4e62606f3f24a793ef61613e09fe778eee6bac31aac9862bcc6488,256'ha2d0a16a8d74c139ef93808715783f79c6cb76638785b4fd6a3bd9073b7cd00f,256'h4c4b4131015200088055258e9b85a4b100000000000000000000000000000000,256'h9dd97ccba0ccdc4058176f201d2460be35f3972d5d16b8b8188894d44d571e91,256'h61547d3c8f64d0e86f8f2bc8d7855dea70b15ab1eee366fbb464c623e9ec301a,256'h8a8bc0beca0fe4bcb75869467b9124d6a64a9336483b9ec8e243d9488a92e797,256'h4c4b413101460708ef23965a553a210c00000000000000000000000000000000,256'habf64b9891c64d576b0e538d422faa1b742e9a8ce155fffdf26afd1e9d92eb72,256'h58b23c20fd1dd4de569188f562886cde16345e5a95f924690994cbb9d5b95353,256'h8a22f48c7588b27f2e08276a6eea1be90a5706c25d410c3472210087c83b5a54,256'h4c4b4131015201083232ccd74de9d06900000000000000000000000000000000,256'h660aab13f96e223b02c4e97e45788af1dc63cc95d60cadfa7b7cdb440af9205f,256'h3ea5a26d1046b81465ef2911ea8b50fc2e9d526d321185072885305962dbd104,256'h0e5575e1bc1eed01fe698a869468c060eb3ea597ea898499edf6217a98fb37dd,256'hf570841ea0ab63958731860482082b3df784e7bac1c41bb10096a6a931f96461,256'hf286763f0b435a2ccec580efe42d4ec970e3e29eeb62f5eabc9f510a8ba9f0eb,256'h5cd9d22ac53a670e2c94f2806543bab79f61b5b864fae4b46e1a6fee26029e2c,256'hf4b40225f77922a3a9b76d7589f5829b4f2aa02a6b3593949c2c37824c7b4ea3};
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
// Drive the actual eight-port interface. Each port can own four in-flight
// 512-byte transactions. Response beats are 64 bytes and keep their ID.
import "DPI-C" function void rank_lab_key(output bit [255:0] key);
import "DPI-C" function void rank_memory_beat(input bit metadata, input longint unsigned address,
                                              output bit [511:0] data);
import "DPI-C" function void rank_reference_operand(input int unsigned token, input int unsigned index,
                                                    output bit [127:0] data);

bit owned[8][4], meta[8][4];
bit [47:0] address[8][4];
integer beat[8][4], issued[8][4], selected[8];
integer words=0, raw_bursts=0, root_bursts=0, tag_bursts=0, responded=0;
integer first_offer=-1, first_word=-1, commits=0, held_command=0, peak_owned=0;
bit damaged, injected=0;
bit [255:0] key_from_fixture;
bit [127:0] expected;
// Fire tape of the reference run (sha256 0b580c375d8d96b4149b7acdedb6d8a228d67d65c818aaddbf1168a6288330be).
localparam int FIRE_TAPE[512] = '{295016,295024,295032,295040,295048,295056,295064,295072,295080,295088,295096,295104,295112,295120,295128,295136,295144,295152,295160,295168,295176,295184,295192,295200,295208,295216,295224,295232,295240,295248,295256,295264,295272,295280,295288,295296,295304,295312,295320,295328,295336,295344,295352,295360,295368,295376,295384,295392,295400,295408,295416,295424,295432,295440,295448,295456,295464,295472,295480,295488,295496,295504,295512,295520,295528,295536,295544,295552,295560,295568,295576,295584,295592,295600,295608,295616,295624,295632,295640,295648,295656,295664,295672,295680,295688,295696,295704,295712,295720,295728,295736,295744,295752,295760,295768,295776,295784,295792,295800,295808,295816,295824,295832,295840,295848,295856,295864,295872,295880,295888,295896,295904,295912,295920,295928,295936,295944,295952,295960,295968,295976,295984,295992,296000,296008,296016,296024,296032,296040,296048,296056,296064,296072,296080,296088,296096,296104,296112,296120,296128,296136,296144,296152,296160,296168,296176,296184,296192,296200,296208,296216,296224,296232,296240,296248,296256,296264,296272,296280,296288,296296,296304,296312,296320,296328,296336,296344,296352,296360,296368,296376,296384,296392,296400,296408,296416,296424,296432,296440,296448,296456,296464,296472,296480,296488,296496,296504,296512,296520,296528,296536,296544,296552,296560,296568,296576,296584,296592,296600,296608,296616,296624,296632,296640,296648,296656,296664,296672,296680,296688,296696,296704,296712,296720,296728,296736,296744,296752,296760,296768,296776,296784,296792,296800,296808,296816,296824,296832,296840,296848,296856,296864,296872,296880,296888,296896,296904,296912,296920,296928,296936,296944,296952,296960,296968,296976,296984,296992,297000,297008,297016,297024,297032,297040,297048,297056,297064,297072,297080,297088,297096,297104,297112,297120,297128,297136,297144,297152,297160,297168,297176,297184,297192,297200,297208,297216,297224,297232,297240,297248,297256,297264,297272,297280,297288,297296,297304,297312,297320,297328,297336,297344,297352,297360,297368,297376,297384,297392,297400,297408,297416,297424,297432,297440,297448,297456,297464,297472,297480,297488,297496,297504,297512,297520,297528,297536,297544,297552,297560,297568,297576,297584,297592,297600,297608,297616,297624,297632,297640,297648,297656,297664,297672,297680,297688,297696,297704,297712,297720,297728,297736,297744,297752,297760,297768,297776,297784,297792,297800,297808,297816,297824,297832,297840,297848,297856,297864,297872,297880,297888,297896,297904,297912,297920,297928,297936,297944,297952,297960,297968,297976,297984,297992,298000,298008,298016,298024,298032,298040,298048,298056,298064,298072,298080,298088,298096,298104,298112,298120,298128,298136,298144,298152,298160,298168,298176,298184,298192,298200,298208,298216,298224,298232,298240,298248,298256,298264,298272,298280,298288,298296,298304,298312,298320,298328,298336,298344,298352,298360,298368,298376,298384,298392,298400,298408,298416,298424,298432,298440,298448,298456,298464,298472,298480,298488,298496,298504,298512,298520,298528,298536,298544,298552,298560,298568,298576,298584,298592,298600,298608,298616,298624,298632,298640,298648,298656,298664,298672,298680,298688,298696,298704,298712,298720,298728,298736,298744,298752,298760,298768,298776,298784,298792,298800,298808,298816,298824,298832,298840,298848,298856,298864,298872,298880,298888,298896,298904,298912,298920,298928,298936,298944,298952,298960,298968,298976,298984,298992,299000,299008,299016,299024,299032,299040,299048,299056,299064,299072,299080,299088,299096,299104};
wire observed_fire=!damaged && words<512 && edges==FIRE_TAPE[words];

task drive_service;
    bit [511:0] data;
    integer p,id,best,count;
    rsp_data=0; rsp_id=0; rsp_last=0; rsp_valid=0; rsp_error=0; phy_idle='1; burst_ready=0;
    for(p=0;p<8;p++) begin
        best=-1; count=0;
        for(id=0;id<4;id++) if(owned[p][id]) begin
            phy_idle[p]=0; count++;
            if(edges-issued[p][id]>=12 && (best<0 || issued[p][id]>issued[p][best])) best=id;
        end
        if(count>peak_owned) peak_owned=count;
        burst_ready[p]=(edges+p)%11!=1;
        selected[p]=(edges+p)%5==4 ? -1 : best;
        if(selected[p]>=0) begin
            id=selected[p];
            rank_memory_beat(meta[p][id],address[p][id]+64*beat[p][id],data);
            if(damaged && !injected && !meta[p][id]) data[16]=!data[16];
            rsp_data[p*512+:512]=data; rsp_id[p*2+:2]=id; rsp_valid[p]=1;
            rsp_last[p]=beat[p][id]==7;
        end
    end
endtask

task sample_service;
    integer p,id;
    for(p=0;p<8;p++) begin
        if(rsp_valid[p] && ref_rsp_ready[p]) begin
            id=selected[p];
            if(damaged && !injected && !meta[p][id]) injected=1;
            if(beat[p][id]==7) owned[p][id]=0;
            beat[p][id]++; responded++;
        end
        if(ref_burst_valid[p] && !burst_ready[p]) held_command++;
        if(ref_burst_valid[p] && burst_ready[p]) begin
            id=ref_burst_id[p*2+:2];
            if(owned[p][id] || ref_burst_address[p*48+:9]!=0) $fatal(1,"invalid native burst");
            owned[p][id]=1; meta[p][id]=ref_burst_metadata[p];
            address[p][id]=ref_burst_address[p*48+:48]; issued[p][id]=edges; beat[p][id]=0;
            if(!meta[p][id]) raw_bursts++;
            else if(address[p][id][15]) tag_bursts++;
            else root_bursts++;
        end
    end
endtask

initial begin
    if ($test$plusargs("damaged")) trace_fd=$fopen("host-trained-damaged-pins.hex","w"); else trace_fd=$fopen("host-trained-pins.hex","w"); if (!trace_fd) $fatal; init_inputs();
    phy_idle='1; record_idle=1; generation=65537; active_token=9707;
    kv_entropy_seed_emulation=256'hda34fbde925ce16fd5a7c3fec40df228356ebc2ca5dac501d4cd44c7c67cbdbf; peer_key=256'h9840d23c10e7e9e14f933493b22992d0931443d30c43f92dd73fff9a54995c97;
    draw_temperature=1; draw_word=13;
    rank_lab_key(key_from_fixture); private_weight_keys=key_from_fixture;
    damaged=$test$plusargs("damaged");
    provision_and_bind();
    local_start=1; tick(); local_start=0; loop_start=edges;
    while(edges-loop_start<100000 && words<512) begin
        drive_service();
        #1; check_pins();
        // The registered return count advances on the target edge. Sample
        // refusal after the PHY has supplied its next beat at the low phase.
        if(ref_errors) break;
        if(ref_embed_offer && first_offer<0) first_offer=edges;
        embed_accept=ref_embed_offer && commits==0 && edges-first_offer>=7;
        #1; check_pins();
        if(embed_accept) commits++;
        if(observed_fire) begin
            if(damaged || commits!=1) $fatal(1,"embedding published without a valid accepted page");
            rank_reference_operand(active_token,words,expected);
            // probe-free image: the operand is not readable; checked by the native and pin replays
            if(first_word<0) first_word=edges;
            words++;
        end
        sample_service();
        tick();
        embed_accept=0;
    end
    $display("BOUNDARY edges=%0d words=%0d raw=%0d root=%0d tag=%0d responses=%0d live_ids=%0d stalls=%0d errors=%0d", edges, words, raw_bursts,root_bursts,tag_bursts,responded,peak_owned,held_command,ref_errors);
    if(!raw_bursts || !root_bursts || !tag_bursts || !responded || peak_owned!=4 || !held_command)
        $fatal(1,"missing physical burst/credit/stall coverage");
    if(damaged) begin
        if(!injected || !ref_errors || words || commits || ref_token_present) $fatal(1,"corrupt page escaped");
        repeat(16) begin
            drive_service(); #1; check_pins();
            if(!ref_errors || observed_fire || ref_token_present || ref_embed_offer)
                $fatal(1,"corrupt page refusal lost");
            sample_service(); tick();
        end
    end else if(words!=512 || commits!=1 || ref_errors || ref_token_present)
        $fatal(1,"trained page did not supply the full row");
    if (emu_errors || sess!=0) $fatal(1,"neighbour emulator: %0d errors, %0d sessions",emu_errors,sess+1);
    $display("LINK %0d die flits, %0d neighbour flits, %0d sessions, emu_errors=%0d",link_flits,nb_flits,sess+1,emu_errors);
    $display("TRAINED damaged=%0d clocks=%0d samples=%0d raw=%0d metadata=%0d tags=%0d replies=%0d peak_ids=%0d held_cmd=%0d offer=%0d first=%0d words=%0d fault=%0d",
             damaged,edges,comparisons,raw_bursts,root_bursts,tag_bursts,responded,peak_owned,
             held_command,first_offer,first_word,words,ref_errors);
    host_report();
    $finish;
end

endmodule
