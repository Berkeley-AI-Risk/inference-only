# Extend the shared flow without changing constraints, layout or RC settings.
rename reports base_reports
proc reports {stage} {
    base_reports $stage
    global real_words next_row accepted parity_sinks flag_peers
    path_report $stage transfer [pinlist $real_words CLK] [pinlist $accepted D]
    path_report $stage row [pinlist $real_words CLK] [pinlist $next_row D]
    path_report $stage bank [pinlist $real_words CLK] [pinlist $parity_sinks D]
    path_report $stage peers [pinlist $flag_peers CLK] [pinlist $accepted D]
}
