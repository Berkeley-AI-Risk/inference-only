"""Compile original and split native ranks together and compare every public pin each phase.

k3 (LKA1) harness, derived from the build owner's partition replay harness (not shipped);
LKA fixture sha256 795afdd21abdc7823bbee4c2597a94613415d7e22614a5643468d86d4c0e3228."""
import argparse
import json
import os
from pathlib import Path
import subprocess

STIMULUS = r"""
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
    compare_all();
endtask
task tick;
    #1; check_pins(); link_pre_edge(); rank_clk=1;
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
    init_inputs();
    phy_idle='1; record_idle=1; generation=65537;
    kv_entropy_seed_emulation=256'hda34fbde925ce16fd5a7c3fec40df228356ebc2ca5dac501d4cd44c7c67cbdbf; private_weight_keys=256'h0123456789012345;
    peer_key=256'h9840d23c10e7e9e14f933493b22992d0931443d30c43f92dd73fff9a54995c97; draw_temperature=1; draw_word=13;
    provision_and_bind();
    active_token=9707; local_start=1; tick(); local_start=0;
    waited=0;
    do begin tick(); waited++; end while (ref_burst_valid==0 && waited<2000);
    if (ref_burst_valid==0 || ref_errors) $fatal(1,"no physical request after legal STEP");
    for (bank=0; bank<8 && !ref_burst_valid[bank]; bank=bank+1) begin end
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
    $finish;
end
"""


SERIAL_TASKS=r"""
task link_edge;
    #1; link_clk=1; #1; link_clk=0; #1; link_ticks=link_ticks+1;
endtask
task reset_link;
    link_clk=0; link_reset_n=0; begin_round=0; allow_ab=0; allow_ba=0;
    link_edge(); link_reset_n=1; #1;
endtask
task finish_round;
    integer ticks;
    ticks=0;
    while (busy && ticks<200) begin
        allow_ab=(link_ticks%3!=0);
        allow_ba=(link_ticks%5>1);
        if (!allow_ab) stall_ab++;
        if (!allow_ba) stall_ba++;
        link_edge(); ticks++;
    end
    if (busy) $fatal(1,"transport failed to finish a round");
    total_rounds++;
endtask
task settle_peer_inputs;
    integer rounds;
    rounds=0;
    while (!settled && rounds<32) begin
        if (!busy) begin begin_round=1; link_edge(); begin_round=0; end
        finish_round(); rounds++;
    end
    if (!settled) $fatal(1,"peer inputs failed to settle");
    if (rounds>max_rounds) max_rounds=rounds;
endtask
task withdraw_during_round;
    begin_round=1; link_edge(); begin_round=0;
    allow_ab=1; allow_ba=0; link_edge();
    allow_ab=0; allow_ba=0; link_edge();
    if (!busy) $fatal(1,"withdrawal requires a partial frame");
    rank_live=0; #1;
    if (cut_rank_keyed || cut_token_present) $fatal(1,"authority still visible during stalled withdrawal");
    mixed_withdrawals++;
endtask
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--serial",action="store_true",help="Settle both cut directions over independently stalled 64-bit transports")
    parser.add_argument("--original-sv",type=Path,help="Record the reference trace from the untouched full-rank/prepare.py SystemVerilog hierarchy")
    parser.add_argument("--trained", action="store_true", help="Check a real 4,096-coordinate embedding and a damaged page against the private fixture")
    options = parser.parse_args()
    if options.trained:
        for variable in ("RANK_PLAINTEXT", "RANK_CIPHERTEXT", "RANK_TAGGED_ROOTS", "RANK_LAB_KEY"):
            if not Path(os.environ.get(variable, "")).is_file():
                parser.error(f"Set {variable} to its existing private fixture")
    if options.serial and options.original_sv:
        parser.error("choose one implementation per replay")
    path = options.directory.resolve()
    ports = json.loads((path/"core.json").read_bytes())["modules"]["card_rank"]["ports"]
    lines = ["module cut_pin_tb;"]
    outputs = []
    inputs = []
    for name, port in ports.items():
        width = len(port["bits"])
        if port["direction"] == "input":
            lines.append(f"logic [{width-1}:0] {name};")
            inputs.append(name)
        else:
            lines.append(f"wire [{width-1}:0] ref_{name}, cut_{name};")
            outputs.append(name)
    if options.serial:
        lines.extend(["logic link_clk,link_reset_n,begin_round,allow_ab,allow_ba;",
                      "wire busy,settled; integer link_ticks=0,total_rounds=0,max_rounds=0;",
                      "integer stall_ab=0,stall_ba=0,mixed_withdrawals=0;"])
    native = options.original_sv
    instances = [("card_rank","ref")]
    if not native:
        instances.append(("rank_cut_rounds" if options.serial else "rank_cut","cut"))
    for mod, prefix in instances:
        pins = [f".{n}({n})" for n in inputs]+[f".{n}({prefix}_{n})" for n in outputs]
        if native:
            # The original board wrapper has two one-element unpacked output arrays.
            for n in ["stage_tag","choices"]:
                width = len(ports[n]["bits"])
                lines.extend([f"wire [{width-1}:0] native_{n}[1];",f"assign ref_{n}=native_{n}[0];"])
                pins[pins.index(f".{n}(ref_{n})")] = f".{n}(native_{n})"
        if prefix=="cut" and options.serial:
            pins.extend("."+n+"("+n+")" for n in ["link_clk","link_reset_n","begin_round","allow_ab","allow_ba","busy","settled"])
        lines.append(f"{mod} {prefix}_rank("+",\n".join(pins)+");")
    lines.extend(["task init_inputs;", *(n+"='0;" for n in inputs), "endtask", "task compare_all;"])
    if not native:
        lines.extend(f'if (ref_{n} !== cut_{n}) $fatal(1,"divergent rank pin {n}");' for n in outputs)
    stimulus = STIMULUS
    tools = Path(__file__).resolve().parent
    if options.trained:
        stimulus = stimulus.split("initial begin", 1)[0] + (tools/"trained_embedding.svh").read_text()
        if not native:
            lines.extend([
                r'if ((ref_rank.die.allowed && ref_rank.die.accepted && ref_rank.die.layer==0) !== (cut_rank.B.\die.allowed  && cut_rank.B.\die.accepted  && cut_rank.B.\die.layer ==0)) $fatal(1,"split physical embedding acceptance differs");',
                r'if (ref_rank.die.allowed && ref_rank.die.accepted && ref_rank.die.layer==0 && ref_rank.die.operand !== cut_rank.B.\die.operand ) $fatal(1,"split physical embedding data differs");',
            ])
    lines.append("endtask")
    if options.serial:
        lines.append(SERIAL_TASKS)
        stimulus = stimulus.replace("    compare_all();", "    settle_peer_inputs(); compare_all();")
        stimulus = stimulus.replace("    init_inputs();", "    init_inputs(); reset_link();")
        stimulus = stimulus.replace("    rank_live=0; #1; check_pins();", "    withdraw_during_round(); #1; check_pins();")
        expected_withdrawals = 0 if options.trained else 1
        stimulus = stimulus.replace("    $finish;", f"""    if (!max_rounds || !stall_ab || !stall_ba || mixed_withdrawals!={expected_withdrawals})
        $fatal(1,"transport coverage missing");
    $display("LINK %0d cycles, %0d completed settling rounds, max %0d rounds in one phase; %0d/%0d stalls; %0d mid-round withdrawals",link_ticks,total_rounds,max_rounds,stall_ab,stall_ba,mixed_withdrawals);
    $finish;""")
    run = "native" if native else "serial" if options.serial else "pin"
    if options.trained:
        run += "-trained"
    lines.append("integer trace_fd;")
    trace_open = f'trace_fd=$fopen("{run}-pins.hex","w");'
    if options.trained:
        trace_open = f'if ($test$plusargs("damaged")) trace_fd=$fopen("{run}-damaged-pins.hex","w"); else ' + trace_open
    stimulus = stimulus.replace("    init_inputs();", "    "+trace_open+" if (!trace_fd) $fatal; init_inputs();")
    packed = "{"+",".join("ref_"+n for n in outputs)+"}"
    stimulus = stimulus.replace("compare_all();", 'compare_all(); $fdisplay(trace_fd,"%0d %h",comparisons,'+packed+');')
    lines.extend([stimulus, "endmodule"])
    bench = run+"_replay.sv"
    (path/bench).write_text("\n".join(lines)+"\n")
    sources = ["card.v","physical.v"]
    if native:
        directory = native.resolve()/"source"
        sources = ["-I"+str(directory)]+[str(directory/name) for name in (directory/"sources.f").read_text().splitlines()]
        sources.append(str(native.resolve()/"card_rank.sv"))
    if options.serial:
        sources.extend(["serial.v","rank_snapshot_link.sv"])
    if options.trained:
        sources.append(str(tools/"trained_memory.cpp"))
    import fcntl
    with open(os.environ.get("BUILD_LOCK", str(path/"build.lock")), "w") as lock, (path/(run+"-build.log")).open("w") as log:
        fcntl.flock(lock, fcntl.LOCK_EX)
        subprocess.run(["verilator","--binary","--timing","--preproc-token-limit","400000","-Wno-fatal",
                        "--top-module","cut_pin_tb","--x-initial","0","--x-assign","0",
                        "--Mdir",run+"-obj","-j",str(options.jobs),*sources,bench],
                       cwd=path,stdout=log,stderr=subprocess.STDOUT,check=True)
    for damaged in ([False, True] if options.trained else [False]):
        label = run+"-damaged" if damaged else run
        args = [str(path/(run+"-obj/Vcut_pin_tb"))]
        if damaged:
            args.append("+damaged")
        with (path/(label+"-run.log")).open("w") as log:
            subprocess.run(args,cwd=path,stdout=log,stderr=subprocess.STDOUT,check=True)
        print((path/(label+"-run.log")).read_text(), flush=True)


if __name__ == "__main__":
    main()
