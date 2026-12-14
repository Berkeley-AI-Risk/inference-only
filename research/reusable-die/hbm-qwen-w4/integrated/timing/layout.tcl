# Run from the mapped lane's directory with TECH and LIBERTY_DIR set.
set tech $env(TECH)
set scripts [file dirname [file normalize [info script]]]
source $scripts/sta.tcl
verified_files $tech $scripts/tech.sha256
read_lef $tech/asap7_tech_1x_201209.lef
read_lef $tech/asap7sc7p5t_28_R_1x_220121a.lef
# The structural reader rejects signed declarations. Width, cell pins and
# constant bits are unchanged because Yosys has already mapped all arithmetic.
set input [open mapped.v]
set output [open gates.v w]
while {[gets $input line] >= 0} {
    regsub {^(\s*wire) signed(\s)} $line {\1\2} line
    puts $output $line
}
close $input
close $output
read_verilog gates.v
link_design av_lane
constrain
initialize_floorplan -utilization 40 -aspect_ratio 1 -core_space 2 -site asap7sc7p5t
source $tech/make_tracks.tcl
source $tech/setRC.tcl
place_pins -hor_layers M4 -ver_layers M5
global_placement -density 0.55 -timing_driven
estimate_parasitics -placement
repair_design
detailed_placement
clock_tree_synthesis -root_buf BUFx4_ASAP7_75t_R -buf_list {BUFx2_ASAP7_75t_R BUFx4_ASAP7_75t_R}
set_propagated_clock [all_clocks]
detailed_placement
estimate_parasitics -placement
repair_timing -setup -max_passes 2
detailed_placement
check_placement
set_routing_layers -signal M2-M7 -clock M4-M7
set_global_routing_layer_adjustment M2-M7 0.25
global_route
estimate_parasitics -global_routing
reports global
write_db global.odb
# The structural reader creates an empty zero_ supply net for debug aliases.
# Never remove a net with a terminal or touch any actual supply connection.
foreach net [[ord::get_db_block] getNets] {
    if {[$net getName] eq "zero_" && [$net getSigType] eq "GROUND" &&
        ![llength [$net getBTerms]] && ![llength [$net getITerms]]} {
        odb::dbNet_destroy $net
    }
}
detailed_route -output_drc route.drc
if {![design_is_routed]} {error "Routing incomplete"}
if {[file size route.drc] > 0} {error "Nonempty detailed-route DRC report"}
define_process_corner -ext_model_index 0 X
extract_parasitics -ext_model_file $tech/rcx_patterns.rules
write_spef extracted.spef
read_spef extracted.spef
report_parasitic_annotation -report_unannotated > extracted-annotation.rpt
reports extracted
report_design_area
write_sdc routed.sdc
write_db routed.odb
puts "AV_LANE_EXTRACTED_STA_COMPLETE"
