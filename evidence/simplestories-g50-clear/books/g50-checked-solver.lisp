(in-package "SV")
(include-book "centaur/fgl/top" :dir :system)
(defun hc-checked-solver ()
  (declare (xargs :guard t))
  (satlink::make-config :cmdline "/bin/sh ./satlink-cadical.sh"
                        :lrat-check t :remove-temps t :mintime 0))
