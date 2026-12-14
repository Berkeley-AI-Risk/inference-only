# Secondary report for the 18 least significant payload-address bits.
# This leaves all clocks and path constraints intact. It does not establish
# that any specific input transition is reachable in the integrated card.
set scripts $env(FLOW)
source $scripts/sta.tcl
read_db routed.odb
constrain
set_propagated_clock [all_clocks]
read_spef extracted.spef
set f [open bits.tsv]
set sources {}
set sinks {}
while {[gets $f line] >= 0} {
    lassign $line reg label bit
    if {$label eq "w_addr" && $bit < 18} { lappend sources $reg }
    if {$label eq "captures" && $bit == 7} { lappend sinks $reg }
}
close $f
if {[llength $sources] != 18 || [llength $sinks] != 1} {error "unexpected address register count"}
path_report extracted address [pinlist $sources CLK] [pinlist $sinks D]
