"""Compile original and split native ranks together and compare every public pin each phase.

Shaped for QWEN_CARD_RANKS=16, QWEN_CARD_BANKS=4 from the 16-die k3 harness by a script (not shipped).

k3 (LKA1) harness, derived from the build owner's partition replay harness (not shipped);
LKA fixture sha256 dcd8b3546bed403522709c861a060f189bb848334631b7e7d1d2a429ccfc922b."""
import argparse
import json
import os
from pathlib import Path
import subprocess

STIMULUS = r"""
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
    parser.add_argument("--define", action="append", default=[], help="NAME=VALUE passed as +define+ to Verilator")
    parser.add_argument("--rank-sv", default="card_rank.sv", help="card_rank file in the --original-sv tree")
    parser.add_argument("--pinmap", type=Path, help="whole-die pinmap.json: ports when the folder has no core.json")
    parser.add_argument("--whole-die", type=Path, help="folder with rank_side_A_*.sv and pinmap.json (gen_whole_die.py)")
    options = parser.parse_args()
    if options.whole_die and (options.original_sv is None or options.serial):
        parser.error("--whole-die needs --original-sv (the tree whose card_rank it wraps) and no --serial")
    if options.whole_die and not options.pinmap:
        options.pinmap = options.whole_die/"pinmap.json"
    if options.trained:
        for variable in ("RANK_PLAINTEXT", "RANK_CIPHERTEXT", "RANK_TAGGED_ROOTS", "RANK_LAB_KEY"):
            if not Path(os.environ.get(variable, "")).is_file():
                parser.error(f"Set {variable} to its existing private fixture")
    if options.serial and options.original_sv:
        parser.error("choose one implementation per replay")
    path = options.directory.resolve()
    pm = json.loads(options.pinmap.read_bytes()) if options.pinmap else None
    if (path/"core.json").exists():
        ports = json.loads((path/"core.json").read_bytes())["modules"]["card_rank"]["ports"]
    else:
        if pm is None or pm.get("board_in_0") != "rank_clk":
            parser.error("no core.json here: give --pinmap of the whole die")
        ports = {"rank_clk": {"direction": "input", "bits": [0]}}
        ports.update({e["pin"]: {"direction": "input", "bits": list(range(e["width"]))} for e in pm["IN"]})
        ports.update({e["pin"]: {"direction": "output", "bits": list(range(e["width"]))} for e in pm["OUT"]})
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
    whole = options.whole_die
    instances = [] if whole else [("card_rank","ref")]
    if whole:
        # The die half of the single-FPGA image: inputs into board_in, outputs out of board_out.
        lines.append(f"wire [{pm['IN_W']}:0] board_in; wire [{pm['OUT_W']-1}:0] board_out; wire [0:0] peer_out;")
        lines.append("assign board_in[0] = rank_clk;")
        for e in pm["IN"]:
            lines.append(f"assign board_in[{e['lsb']+1}+:{e['width']}] = {e['pin']};")
        for e in pm["OUT"]:
            lines.append(f"assign ref_{e['pin']} = board_out[{e['lsb']}+:{e['width']}];")
        if sorted([e["pin"] for e in pm["IN"]]+["rank_clk"]) != sorted(inputs) or [e["pin"] for e in pm["OUT"]] != outputs:
            parser.error("pin map and ports disagree")
        lines.append("rank_side_A ref_rank(.board_in(board_in),.peer_in(1'b0),.peer_out(peer_out),.board_out(board_out));")
    if not native:
        instances.append(("rank_cut_rounds" if options.serial else "rank_cut","cut"))
    for mod, prefix in instances:
        pins = [f".{n}({n})" for n in inputs]+[f".{n}({prefix}_{n})" for n in outputs]
        if native and not whole:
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
        if whole:
            stimulus = stimulus.replace("ref_rank.die.", "ref_rank.rank.die.")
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
    run = "whole" if whole else "native" if native else "serial" if options.serial else "pin"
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
        sources.append(str(native.resolve()/options.rank_sv))
        if whole:
            sources.extend(str(f) for f in sorted(whole.resolve().glob("rank_side_A*.sv")))
    sources = [*("+define+"+d for d in options.define), *sources]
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
