create_clock -name board50 -period 20.000 -waveform {0 10.000} [get_ports {clk_50mhz}]
create_generated_clock -name core26p923 -source [get_ports {clk_50mhz}] -master_clock [get_clocks {board50}] -multiply_by 7 -divide_by 13 [get_pins {pll/u_pll/PLL_inst/CLKOUT0}]
