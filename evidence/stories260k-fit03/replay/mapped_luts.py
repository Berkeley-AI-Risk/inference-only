"""Read the fitted Verilog hierarchy and extract primitive LUT drivers and register pins."""
import re


class Module:
    def __init__(self, name, text):
        self.name = name
        self.ports = {}
        for direction, high, low, port in re.findall(
            r"^(input|output) (?:\[(\d+):(\d+)\] )?(\w+);", text, re.M
        ):
            bits = [f"{port}[{i}]" for i in range(int(high), int(low) - 1, -1)] if high else [port]
            self.ports[port] = direction, bits
        parameters = {
            (key, parameter): value for key, parameter, value in
            re.findall(r"^defparam (\S+)\s*\.(\w+)=([^;]+);", text, re.M)
        }
        self.cells = []
        for kind, name, body in re.findall(r"^  (\w+) (\S+)\s+\(\s*(.*?)\n\);", text, re.M | re.S):
            pins = {key: value.strip() for key, value in re.findall(r"\.(\w+)\(([^()]*)\)", body)}
            self.cells.append((kind, name, pins, parameters.get((name, "INIT"))))


def split_signal(expr):
    """Expand one fitted port expression into bits, most significant first."""
    if expr.startswith("{"):
        return [bit for item in expr[1:-1].split(",") for bit in split_signal(item.strip())]
    vector = re.fullmatch(r"(\w+)\[(\d+):(\d+)\]", expr)
    if vector:
        name, high, low = vector.groups()
        return [f"{name}[{i}]" for i in range(int(high), int(low) - 1, -1)]
    return [expr]


def flatten(text, top, *, muxes=False):
    """Map each LUT or constant output to (INIT, pins ordered I0 first) in top coordinates.

    A signal outside the returned gate dictionary must be bound or left unconstrained.
    Flop outputs mark the clock boundary. Their original clock, enable and data pins
    are returned separately. Intermediate ports may be split or renamed by Gowin.
    """
    modules = {
        name: Module(name, body)
        for name, body in re.findall(r"^module (\w+)\b(.*?)^endmodule", text, re.M | re.S)
    }
    gates = {}
    flops = {}

    def add(path, name, mapping):
        def wire(signal):
            return mapping.get(signal, path + signal)

        for kind, instance, pins, init in modules[name].cells:
            if kind in modules:
                portmap = {}
                for port, expression in pins.items():
                    names = modules[kind].ports[port][1]
                    signals = split_signal(expression)
                    if len(names) != len(signals):
                        raise ValueError(f"Unresolved vector connection at {name}.{instance}.{port}")
                    portmap.update(zip(names, map(wire, signals)))
                add(f"{path}{instance}/", kind, portmap)
            elif kind in ("GND", "VCC"):
                output = wire(next(iter(pins.values())))
                gates[output] = int(kind == "VCC"), []
            elif re.fullmatch(r"LUT[1-4]", kind):
                count = int(kind[-1])
                output = wire(pins["F"])
                if output in gates or set(pins) != {"F"} | {f"I{i}" for i in range(count)}:
                    raise ValueError(f"Ambiguous LUT pins at {name}.{instance}")
                bits, digits = init.split("'h")
                if int(bits) != 2 ** count:
                    raise ValueError(f"Wrong LUT width at {name}.{instance}")
                gates[output] = int(digits, 16), [wire(pins[f"I{i}"]) for i in range(count)]
            elif muxes and re.fullmatch(r"MUX2_LUT[5-8]", kind):
                output = wire(pins["O"])
                if output in gates or set(pins) != {"O", "S0", "I0", "I1"}:
                    raise ValueError(f"Ambiguous native MUX pins at {name}.{instance}")
                # INIT 0xca is I0 if S0=0 and I1 if S0=1 for pin order I0,I1,S0.
                gates[output] = 0xca, [wire(pins[k]) for k in ("I0", "I1", "S0")]
            elif kind.startswith("DFF"):
                output = wire(pins["Q"])
                if output in flops:
                    raise ValueError(f"Ambiguous register output {output}")
                flops[output] = kind, {key: wire(signal) for key, signal in pins.items()}

    add("", top, {})
    return modules, gates, flops
