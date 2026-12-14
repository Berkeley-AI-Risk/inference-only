# Replay the extracted STA using the frozen routed database and SPEF.
set scripts [file dirname [file normalize [info script]]]
source $scripts/sta.tcl
read_db routed.odb
constrain
set_propagated_clock [all_clocks]
read_spef extracted.spef
report_parasitic_annotation -report_unannotated > readback-annotation.rpt
# Check every unannotated driver's real OpenDB connectivity. Dummy clock
# loads and kept debug aliases can have an output without a timing sink.
set fd [open readback-annotation.rpt]
set annotation [read $fd]
close $fd
if {![regexp {Found 0 partially unannotated drivers} $annotation]} {
    error "Partial parasitic coverage"
}
set checked 0
set clock_loads 0
foreach line [split $annotation "\n"] {
    if {![regexp {^ (\S+)$} $line -> pin]} {continue}
    if {![regexp {^([^/]+)/([^/]+)$} $pin -> name port]} {error "Unknown driver $pin"}
    set inst [[ord::get_db_block] findInst $name]
    set iterm [$inst findITerm $port]
    set net [$iterm getNet]
    if {$net ne "NULL" && ([llength [$net getITerms]] > 1 || [llength [$net getBTerms]] > 0)} {
        error "Unannotated output $pin drives a sink"
    }
    if {[string match "clkload*" $name]} {incr clock_loads}
    incr checked
}
if {![regexp {Found ([0-9]+) unannotated drivers} $annotation -> count] || $checked != $count} {
    error "Unaccounted parasitic annotation entries"
}
puts "UNANNOTATED_SINKLESS_CTS_OUTPUTS $clock_loads"
puts "UNANNOTATED_SINKLESS_OUTPUTS $checked"
reports readback
write_sdc readback.sdc
report_design_area
puts "AV_LANE_READBACK_COMPLETE"
