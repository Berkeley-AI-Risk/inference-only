"""check_card.py SCENARIO LOG : judge a full card log by the rules in ../README.md. Independent of the bench's own verdict line."""
import re, sys
def judge(sc, t):
    bad = []
    need = lambda ok, m: None if ok else bad.append(m)
    need(len(re.findall(r"^PASS scenario %s, 0 errors" % sc, t, re.M)) == 1, "no single PASS line for this scenario")
    need(not re.search(r"^FAIL|^ERROR|FAILS$", t, re.M), "a FAIL, ERROR or failed rule line")
    held = re.findall(r"^RULE (\S+) .*: holds$", t, re.M)
    want = {"clean": ["C1/W1", "C6", "C4", "C2", "C3", "C4", "C5"], "wrong_page": ["C1/W1", "C6", "C4", "W2", "W3", "W4"]}.get(sc, ["C6", "C4", "N1", "N2", "N3"])
    need(sorted(held) == sorted(want), "rule lines %s, expected %s" % (held, want))
    need("scenario " + sc in t.split("phase reset")[0], "log of another scenario")
    m = re.search(r"^collectives (\d+), complete on all eight dies (\d+); words read equal to sent (\d+), different (\d+); loaded words equal to golden (\d+), different (\d+)", t, re.M)
    c = tuple(map(int, m.groups())) if m else None
    g = re.search(r"^GAP .*asking: (\d+) .*longest wait of one die: (\d+)", t, re.M)
    toks = re.findall(r"^\[[^\]]*\] TOKEN (\d+) mask 0x(..): ([\d ]+) \((\d+) clocks", t, re.M)
    out = re.search(r"^tokens:([ \d]*)$", t, re.M)
    need(c and out, "no summary lines")
    fp = [int(x) for x in re.findall(r"^die \d: .*fault pin (\d)", t, re.M)]
    need(len(fp) == 8, "not eight die lines")
    if sc == "clean":
        need(c == (76, 76, 135552, 0, 16944, 0), "collective and word counts %s" % (c,))
        need(out and out.group(1).split() == ["229311", "134352"], "tokens %s" % (out and out.group(1)))
        need([x[2].split() for x in toks] == [["229311"] * 8, ["134352"] * 8] and all(x[1] == "ff" for x in toks), "token lines %s" % toks)
        need(g and int(g.group(2)) < 65536, "longest wait")
        need(not any(fp), "a fault pin")
        need(not re.search(r" STOP: ", t), "a die stopped")
    else:
        need(not toks and out and not out.group(1).strip(), "a token left")
        need(c and c[3] == 0 and c[5] == 0, "a wrong word")
        need(" fed" in t if sc == "wrong_page" else "token written to all dies although run_enable" in t, "the token was not offered")
        if sc == "wrong_page":
            s = re.findall(r"clk\s+(\d+)\] die (\d) STOP: (.*)", t)
            need(len(s) == 8 and s and s[0][1] == "3" and all(int(x[0]) > int(s[0][0]) for x in s[1:]), "die 3 is not the first of eight to stop")
            need(s and re.search(r" opener 0 .*table_ok 1 root_fault 1 root_cause 0x01\)", s[0][2]), "die 3's cause is not the fingerprint alone")
        else:
            need(c and c[1] == 0, "a collective completed")
            for r in (3, 4, 5):
                need(re.search(r"^die %d: linked at 0, run pin at session clock 0, .*beats 0 tags 0,.*request clocks 0," % r, t, re.M), "die %d linked, ran or read memory" % r)
    return bad
if __name__ == "__main__":
    b = judge(sys.argv[1], open(sys.argv[2], errors="replace").read())
    print("CHECK %s: %s" % (sys.argv[1], "PASS" if not b else "FAIL")); [print("  -", x) for x in b]; sys.exit(bool(b))
