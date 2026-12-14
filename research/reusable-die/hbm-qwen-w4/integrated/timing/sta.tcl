proc verified_files {directory manifest} {
    set fd [open $manifest]
    set names {}
    while {[gets $fd line] >= 0} {
        lassign $line digest name
        set path [file join $directory $name]
        if {[lindex [exec sha256sum $path] 0] ne $digest} {error "Hash mismatch: $path"}
        lappend names $name
    }
    close $fd
    return [lsort $names]
}
set libs [verified_files $env(LIBERTY_DIR) $scripts/lib.sha256]
if {$libs ne [lsort [glob -tails -directory $env(LIBERTY_DIR) *.lib]]} {
    error "Expected exactly the five ASAP7 RVT TT libraries"
}
foreach f $libs {read_liberty [file join $env(LIBERTY_DIR) $f]}

proc constrain {} {
    set_cmd_units -time ps -capacitance fF -resistance kOhm
    create_clock -name core -period 1000 [get_ports clk]
    set inputs [all_inputs -no_clocks]
    set_input_delay -clock core 0 $inputs
    set_output_delay -clock core 0 [all_outputs]
    set_driving_cell -lib_cell BUFx2_ASAP7_75t_R $inputs
    set_load 1.0 [all_outputs]
}

source pins.tcl
proc pinlist {cells port} {
    set names [lmap cell $cells {format "%s/%s" $cell $port}]
    set pins [get_pins $names]
    if {[llength $pins] != [llength $cells]} {error "Lost clock or data pin in $names"}
    return $pins
}
proc path_report {stage name from to} {
    set filter [list -path_delay max -from $from -to $to]
    if {![llength [find_timing_paths {*}$filter]]} {error "No path for $name"}
    report_checks {*}$filter -format full_clock_expanded -digits 2 -fields {slew capacitance fanout} > $stage-$name.rpt
}
proc reports {stage} {
    global sum raw bank
    path_report $stage all [all_registers -clock_pins] [all_registers -data_pins]
    if {[info exists raw]} {
        path_report $stage raw_add [pinlist [concat $sum $bank] CLK] [pinlist $raw D]
        path_report $stage round [pinlist $raw CLK] [pinlist $sum D]
        path_report $stage bank_write [pinlist $sum CLK] [pinlist $bank D]
    } else {
        path_report $stage feedback [pinlist $sum CLK] [pinlist $sum D]
    }
    report_checks -path_delay min -from [all_registers -clock_pins] -to [all_registers -data_pins] -format full_clock_expanded -digits 2 > $stage-hold.rpt
    check_setup -verbose > $stage-constraints.rpt
}
