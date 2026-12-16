"""Recompute Ergo timing arithmetic from public counters with Python 3.9+."""
from collections import Counter
import csv
import json
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
DIE = HERE.parents[1] / "moe-die-ergo-r3"
HZ = 565_000_000


def require(condition, message):
    if not condition:
        raise ValueError(message)


def data(name):
    return json.loads((HERE / name).read_text(encoding="utf-8"))


def rows(name, count):
    with (HERE / name).open(encoding="ascii", newline="") as f:
        table = [{k: int(v) for k, v in r.items()} for r in csv.DictReader(f)]
    require(len(table) == count, name + " row count")
    return table


def hbm():
    doc = data("hbm.json")
    cfg, common = doc["experiment"], doc["all_profiles"]
    require(cfg["core_MHz_assumed"] * 10**6 == HZ and cfg["layers"] == 64, "configuration")
    trace = rows("requests.csv", 1650)
    require([r["layer"] for r in trace] == sorted(r["layer"] for r in trace), "layer order")
    require(all(r["words"] > 0 for r in trace), "word counts")
    reference = (DIE / "evidence/bf16-word-counts.md").read_text(encoding="utf-8")
    expected = re.findall(r"^\| (\d+) \| (\d+) \| ([\d,]+) \| 0 \| 0 \|$", reference, re.M)
    require(len(expected) == 65, "published layer counts")
    for layer, n, words in expected:
        group = [r for r in trace if r["layer"] == int(layer)]
        require([r["stage"] for r in group] == list(range(1, int(n)+1)), "stage order")
        require(sum(r["words"] for r in group) * cfg["reference_peer_sequencers"]
                == int(words.replace(",", "")), "layer word count")
    require(len(trace) == common["collectives_requested_completed_and_checked"], "exchanges")
    require(sum(r["words"] for r in trace) == common["rank_0_words"], "local words")
    require(common["rank_0_words"] * 7 == common["peer_word_comparisons"] == 242207, "peer words")
    require(common["matches_reference"] and common["output_token"] == 85542, "token")
    for field in ("missing_collectives", "differing_words", "out_of_region_reads",
                  "out_of_fence_K_V_writes", "requests_without_run_permission"):
        require(common[field] == 0, field)
    collective = sum(r["duration"] for r in trace)
    require(collective == common["collective_cycles"], "collective clocks")
    kv = common["K_V_read_beats"] + common["K_V_write_beats"]
    require(common["K_V_read_beats"] % 5 == 0, "complete read records")
    require(common["K_V_records_written"] * 5 == common["K_V_write_beats"], "record length")
    payload = (common["weight_beats"] + kv * 4 // 5) * cfg["beat_bytes"]
    moved = (common["weight_beats"] + common["tag_beats"] + kv) * cfg["beat_bytes"]
    require((payload, moved) == (common["payload_bytes"], common["transferred_bytes"]), "traffic")
    profiles = doc["profiles"]
    require(set(profiles) == {"legacy", "ideal", "nominal", "conservative"}, "profiles")
    require(f'{profiles["legacy"]["step_cycles"]:,} clocks for the step' in reference, "original timing")
    for name, p in profiles.items():
        cycles = p["output_cycle"] - p["input_cycle"]
        require(cycles == p["step_cycles"] == p["cycles_outside_collectives"] + collective, name)
        require(cycles - HZ//250 == p["cycles_over_4_ms"], name + " budget")
        previous = done = 0
        parts = Counter()
        for i, r in enumerate(trace, 1):
            require(i == r["exchange"] and r[name] > done and r["duration"] > 0, "chronology")
            if r["layer"] == 0:
                key = "dense"
            elif r["layer"] == 64:
                key = "final_norm_and_head"
            else:
                key = "MoE_stage_2_to_3" if r["stage"] == 3 else "other_MoE"
            parts[key] += r[name] - previous
            previous, done = r[name], r[name] + r["duration"]
        require(cycles > done, "head completion")
        parts["final_norm_and_head"] += cycles - previous
        require(dict(parts) == p["interval_cycles"], name + " stage intervals")
        rate = HZ / cycles
        for field, value in [("projected_tokens_s", rate), ("projected_ms", 1000/rate),
                             ("payload_TB_s", payload*rate/1e12),
                             ("transferred_TB_s", moved*rate/1e12)]:
            require(round(value, 6) == p[field], name + " " + field)
        if "timing_ps" in p["service"]:
            raw = cfg["lanes"] * cfg["beat_bytes"] / p["service"]["timing_ps"]["beat"]
            require(round(raw, 6) == p["raw_TB_s"], name + " bandwidth")
            require(round(100 * moved * rate / 1e12 / raw, 4) == p["transferred_pct_of_raw"], name)
        print(f"{name:14} {cycles:9,} clocks   {rate:6.2f} tokens/s")
    return trace


def communication(requests):
    doc = data("communication.json")
    require(doc["assumed_core_MHz"] * 10**6 == HZ and doc["dies"] == 8, "card")
    card = doc["two_layer_card"]
    trace = rows("phases.csv", card["matched_rank_intervals"])
    require(len(trace) == 8 * card["collectives_per_rank"] == 304, "two layers")
    delta = card["extra_request_to_grant_periods_per_rank"]
    for i in range(38):
        group = trace[8*i:8*i+8]
        require([(r["exchange"], r["rank"]) for r in group] == [(i+1, k) for k in range(8)], "rank order")
        envelope = {}
        for mode in ("direct", "phased"):
            start = min(r[mode+"_request"] for r in group)
            ready = max(r[mode+"_prepare"] for r in group)
            last = max(r[mode+"_grant"] for r in group)
            require(ready < min(r[mode+"_grant"] for r in group), "grant before all prepared")
            require(all(r[mode+"_request"] < r[mode+"_prepare"] for r in group), "prepare order")
            require((last-ready)/2 == card["last_prepare_to_last_grant_periods"][mode], mode)
            envelope[mode] = (last-start)/2
        require(envelope["phased"]-envelope["direct"] == card["extra_earliest_request_to_last_grant_periods"],
                "card-wide interval")
        for r in group:
            direct = r["direct_grant"] - r["direct_request"]
            require(r["phased_grant"] - r["phased_request"] - direct == 2*delta, "rank interval")
    for mode in ("direct", "phased"):
        tokens = card[mode+"_token_half_periods"]
        require(len(tokens) == 8 and max(tokens)/2 == card[mode+"_card_periods"], "card completion")
        require(all(tokens[r["rank"]] > r[mode+"_grant"] for r in trace), "grant before token")
    sweep = doc["separate_endpoint_sensitivity"]
    sizes = Counter(r["words"] for r in requests)
    require(dict(zip(sweep["words_per_rank"], sweep["exchanges_per_token"])) == sizes, "size mix")
    run = doc["historical_full_depth"]
    pairs = rows("feedback.csv", run["matched_exchanges"])
    n = run["collectives_per_token"]
    require(len(pairs) == 2*n == 3300 and run["exchange_delta_clocks_each"] == delta, "feedback count")
    require([r["direct_duration"] for r in pairs[:n]] == [r["duration"] for r in requests],
            "first-step direct durations")
    for i, r in enumerate(pairs, 1):
        require(r["exchange"] == i and r["hold"] == delta, "feedback schedule")
        require(r["direct_duration"] > 0 and r["to_all_prepared"] > 0, "feedback durations")
        require(r["with_delay_duration"] == r["direct_duration"] + delta
                == r["to_all_prepared"] + r["hold"] + 1, "feedback grant")
    for mode, field in (("direct", "direct_duration"), ("with_calibrated_delay", "with_delay_duration")):
        sample = run[mode]
        sums = [sum(r[field] for r in pairs[j:j+n]) for j in (0, n)]
        require(sums == sample["collective_clocks"], mode + " collective time")
        total = sum(sample["step_clocks"]) + run["feedback_clocks"]
        require(total == sample["two_step_clocks"], mode + " elapsed")
        rate = 2*HZ/total
        require(round(rate, 6) == sample["projected_tokens_per_second"], mode + " rate")
        print(f"Earlier build, {mode:22} {total:,} clocks   {rate:.2f} tokens/s")
    extra = [b-a for a,b in zip(run["direct"]["step_clocks"], run["with_calibrated_delay"]["step_clocks"])]
    require(n*delta == run["added_collective_clocks_per_token"], "hold total")
    require(extra == run["net_extra_step_clocks"], "net effect")
    require([x-n*delta for x in extra] == run["change_outside_collectives_clocks"], "overlap")
    cost = doc["illustrative_active_link_cost"]
    watts = 2 * doc["lanes_per_direction"] * doc["assumed_Gb_per_second_per_lane"] * cost["reference_pJ_per_bit"]/1000
    require(round(watts, 3) == cost["phy_W_per_die"] and round(8*watts, 3) == cost["phy_W_per_ring"], "I/O power")
    subtotal = 8 * (watts + cost["receive_store_W_per_die"])
    require(round(subtotal, 3) == cost["phy_plus_receive_stores_W_per_ring"], "power subtotal")
    for dims, area in (("reference_block_dimensions_um", "io_block_area_per_die_mm2"),
                       ("reference_footprint_um", "enclosing_bump_footprint_per_die_mm2")):
        w,h = cost[dims]
        require(round(4*w*h/1e6, 3) == cost[area], "area scaling")
    print(f"Added {delta} clocks per exchange, {n*delta:,} per token. Illustrative link subtotal {subtotal:.2f} W.")


def physical_counter(run):
    require(run["platform"] == "AWS F2 Small Shell" and run["active_fpgas"] == 1
            and run["workload"] == "Counter only", "physical test scope")
    words = run["words_per_beat"]
    require(run["word_bits"] == 32 and words == 16, "counter word layout")
    frames, patches = run["full_input_frames"], run["patch_word_counts"]
    snapshots = run["output_snapshots"]
    rx, tx = run["input_beats_per_frame"], run["output_beats_per_snapshot"]
    fast, slow = run["fast_pulses_per_command"], run["slow_commands"]
    require((frames, patches, snapshots, rx, tx) == (4, [4], 7, 176, 45), "counter frames")
    require(fast == [1, 255, 1, 256, 255, 1, 256] and slow == 4
            and run["control_commands"] == 3, "counter command sequence")
    # A patch writes only the changed words but scans a complete input frame.
    # Each input scan and output snapshot uses one extra SCAN pulse.
    inputs = frames + len(patches)
    observed = run["measured"]
    require(observed["completed_commands"] == run["control_commands"] + inputs + snapshots
            + len(fast) + slow, "counter commands")
    require(observed["fast_acknowledgments"] == sum(fast)
            and observed["slow_acknowledgments"] == slow, "counter clock acknowledgments")
    require(observed["scan_acknowledgments"] == inputs * (rx + 1) + snapshots * (tx + 1),
            "counter scan acknowledgments")
    require(observed["input_words_written"] == frames * rx * words + sum(patches)
            and observed["output_words_checked"] == snapshots * tx * words, "counter words")
    print("Single-FPGA counter totals consistent for 26 commands and 5,040 checked output words.")


def fpga():
    doc = data("fpga.json")
    physical_counter(doc["physical_counter"])
    require(doc["implementation"]["interface_bits"] == 512, "partition width")
    partitions = doc["implementation"]["partitions"]
    require([p["partition"] for p in partitions] == list(range(4)), "partition IDs")
    for p in partitions:
        require(p["fully_routed_nets"] == p["routable_nets"] > 0, "routing")
        require(min(p["worst_setup_slack_ns"], p["worst_hold_slack_ns"]) >= 0, "slack")
        require(p["setup_failures"] == p["hold_failures"] == p["pulse_width_failures"] == 0, "timing")
    clock = doc["clock_contract"]
    require(clock["target_mhz"] == 40 and clock["minimum_slow_period_us"] == 40
            and clock["minimum_all_clocks_stopped_at_handoff_us"] == 1
            and clock["cross_domain_data_delay_budget_ns"] == 100
            and clock["gated_clock_warnings_remain"], "timing assumptions")
    require(clock["fabric_period_ns"] == clock["scan_period_ns"] == 1000/clock["target_mhz"], "period")
    rtl, peer = doc["connected_rtl"], doc["peer_startup"]
    require(rtl["stopped_before"] == "Model admission" and peer["stopped_before"] == "Link binding",
            "startup coverage")
    require(rtl["matched"] == rtl["compared"] == 8399 and rtl["digest_bits"] == 64, "digest count")
    require(peer["peer_key_gates_reached"] == peer["simulated_peers"] == 7, "peer gates")
    require(peer["admission_beats_per_peer"]*7 == peer["total_peer_admission_beats"] == 28, "admission")
    print("Four partition reports consistent. 8,399 matching digests and seven simulated peer key gates.")


if __name__ == "__main__":
    communication(hbm())
    fpga()
