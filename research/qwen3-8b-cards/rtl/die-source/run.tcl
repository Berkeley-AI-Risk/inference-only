set root [file dirname [file normalize [info script]]]
set dest [file join $root reports]
file mkdir $dest
cd [file join $root source]
set part xcu55c-fsvh2892-2L-e
create_project -in_memory -part $part
set_param general.maxThreads 2
set_property include_dirs [list [pwd]] [current_fileset]
set f [open sources.f]; set manifest [read $f]; close $f
foreach name [split $manifest "\n"] {
    if {$name ne ""} {read_verilog -sv $name}
}
read_verilog -sv [file join $root card_rank.sv]
read_xdc [file join $root clock.xdc]
synth_design -mode out_of_context -top card_rank -part $part -include_dirs [list [pwd]]
report_utilization -file [file join $dest util.rpt]
report_utilization -hierarchical -hierarchical_depth 4 -file [file join $dest hier.rpt]
if {[llength [get_cells -hier -quiet -filter {IS_BLACKBOX == 1}]]} {error "Unresolved black box"}
report_clocks -file [file join $dest clocks.rpt]
if {[llength [get_clocks rank_core]] != 1} {error "Missing rank clock"}
set check [get_drc_checks -quiet UTLZ-1]
if {[llength $check]} {report_drc -checks $check -file [file join $dest synth-drc.rpt]}
opt_design
report_utilization -file [file join $dest opt-util.rpt]
if {[llength $check]} {report_drc -checks $check -file [file join $dest opt-drc.rpt]}
place_design
phys_opt_design
route_design
report_route_status -file [file join $dest route.rpt]
report_timing_summary -report_unconstrained -file [file join $dest timing.rpt]
