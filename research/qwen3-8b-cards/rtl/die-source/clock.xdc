create_clock -period 20.000 -name rank_core [get_ports -regexp {^rank_clk(\[0\])?$}]
