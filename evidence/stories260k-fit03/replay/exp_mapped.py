"""Extract the fitted EXP port bindings and the raw gates that drive them."""
import re

from mapped_luts import flatten, split_signal


def lisp(value):
    if isinstance(value, str):
        return '"' + value.replace("\\", "\\\\").replace('"', '\\"') + '"'
    if isinstance(value, int):
        return str(value)
    return "(" + " ".join(map(lisp, value)) + ")"


def check_exp_cells(module):
    cells = {instance: pins for kind, instance, pins, _ in module.cells if kind == "pROM"}
    if len(cells) != 8:
        raise ValueError("Expected eight EXP nibble planes")
    for i in range(8):
        name = f"value_mem_value_mem_0_{i}_s"
        pins = cells[name]
        common = tuple(pins[k] for k in ("CLK", "CE", "OCE", "RESET"))
        if common != ("core_clk", "value_mem_21", "GND", "GND"):
            raise ValueError(f"Wrong clock, enable or reset at {name}")
        if split_signal(pins["AD"]) != [f"exp_index[{j}]" for j in reversed(range(12))] + ["GND", "GND"]:
            raise ValueError(f"Wrong physical address at {name}")
        used = min(4, 31 - 4 * i)
        if split_signal(pins["DO"])[-used:] != [f"low_data_q[{4 * i + j}]" for j in reversed(range(used))]:
            raise ValueError(f"Wrong output-bit binding at {name}")


def circuit(project):
    text = (project / "impl/gwsynthesis/stories260k.vg").read_text()
    modules, gates, flops = flatten(text, "stories260k_core")
    check_exp_cells(modules["board1_fixed_attention_exp_lut_sync"])
    selector = flops["endpoint_select_q"][1]
    valid = flops["exp_valid"][1]
    if (selector["CLK"], selector["RESET"], valid["CLK"]) != ("core_clk", "exponential/GND", "core_clk"):
        raise ValueError("Wrong EXP selector or valid register clock/reset")
    if selector["CE"] != valid["D"]:
        raise ValueError("Selector and valid flop have different request pins")

    data = []
    for i in range(64):
        kind, pins = flops[f"simple_value[{i}]"]
        if (kind, pins["CLK"], pins["RESET"], pins["CE"]) != ("DFFRE", "core_clk", "GND", "simple_value_63_12"):
            raise ValueError(f"Unexpected capture wiring on simple_value[{i}]")
        data.append(pins["D"])
    targets = [valid["D"], selector["D"], "exponential/value_mem_21", "simple_value_63_12",
               *[f"exp_index[{i}]" for i in range(12)], *data]

    visited = set()
    nodes = []
    leaves = set()

    def visit(net):
        if net in visited:
            return
        visited.add(net)
        # This fitted permission pin drops when the service decodes CLEAR.
        if net == "n216_7" or net not in gates:
            leaves.add(net)
            return
        table, inputs = gates[net]
        for signal in inputs:
            visit(signal)
        nodes.append([net, table, *inputs])

    for target in targets:
        visit(target)
    named = {"busy_Z": ["busy", 0], "fault": ["fault", 0], "service_rst_n": ["rst", 0],
             "n216_7": ["permit", 0], "endpoint_select_q": ["endpoint", 0]}
    bindings = []
    unknown = 0
    for net in sorted(leaves):
        vector = re.fullmatch(r"(pc|age|a_operand|low_data_q)\[(\d+)\]", net)
        if vector:
            bindings.append([net, vector.group(1), int(vector.group(2))])
        elif net in named:
            bindings.append([net, *named[net]])
        else:
            bindings.append([net, "other", unknown])
            unknown += 1
    return nodes, targets, bindings, unknown


def stage_native_inputs(project, work):
    nodes, targets, bindings, extra = circuit(project)
    with (work / "exp-native-inputs.lisp").open("w") as stream:
        print('(in-package "ACL2")', file=stream)
        for key, values in [("gates", nodes), ("outputs", targets), ("cuts", bindings)]:
            print(f"(defconst *s14-exp-native-{key}* '( ", file=stream)
            for value in values:
                print(lisp(value), file=stream)
            print("))", file=stream)
    return len(nodes), extra
