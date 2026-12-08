open_project [file join [pwd] pilot.gprj]
set_option -verilog_std sysv2017
set_option -top_module stories260k_board
set_option -output_base_name stories260k
set_option -opt_goal area
set_option -use_cpu_as_gpio 1
set_option -use_mspi_as_gpio 1
set_option -correct_hold_violation 1
set_option -timing_driven 1
if {[catch {run syn} result options]} {puts stderr $result; exit 1}
puts "STORIES260K_SYN_COMPLETE"
flush stdout
if {[catch {run pnr} result options]} {puts stderr $result; exit 1}
puts "STORIES260K_ROUTE_COMPLETE"
run close
exit 0
