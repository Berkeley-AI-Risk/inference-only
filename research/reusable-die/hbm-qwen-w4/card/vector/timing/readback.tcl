# Replay the extracted STA using the frozen routed database and SPEF.
# Reuse the integrated timing checks and also verify the unused sign
# pins of the nonnegative-only accumulator and positive activation scale.
set scripts [file normalize [file join [file dirname [info script]] ../../../integrated/timing]]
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
set unused_signs 0
foreach line [split $annotation "\n"] {
    if {![regexp {^ (\S+)$} $line -> pin]} {continue}
    if {[regexp {^(terms_in\[(31|63|95|127|159|191|223|255)\]|scale\[31\])$} $pin]} {
        set term [[ord::get_db_block] findBTerm $pin]
        if {$term eq "NULL" || [$term getIoType] ne "INPUT"} {error "Unknown port $pin"}
        set net [$term getNet]
        if {$net ne "NULL" && ([llength [$net getITerms]] || [llength [$net getBTerms]] != 1)} {
            error "Unannotated sign input $pin drives a sink"
        }
        incr unused_signs
        incr checked
        continue
    }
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
if {$unused_signs ni {0 1 8}} {error "Incomplete sign port set"}
if {$unused_signs} {puts "UNANNOTATED_SINKLESS_SIGN_INPUTS $unused_signs"}
puts "UNANNOTATED_SINKLESS_CTS_OUTPUTS $clock_loads"
puts "UNANNOTATED_SINKLESS_OUTPUTS $checked"
reports readback
write_sdc readback.sdc
report_design_area
puts "AV_LANE_READBACK_COMPLETE"
