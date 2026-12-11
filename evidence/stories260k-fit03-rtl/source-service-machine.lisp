(in-package "SV")
(include-book "fit03-source"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defconst *s03-service-contacts*
  '("rst_n" "uart_rx" "uart_tx" "rx_valid" "rx_byte" "rx_index" "tx_index" "sending"
    "opcode" "low_byte" "high_byte" "checksum" "pending_seed" "wait_clocks"
    "byte_in" "settings" "packet" "timed_out" "valid_crc" "normal" "argument"
    "clear" "append_ok" "start" "seed_write" "respond" "response_token" "kind"
    "length" "cached" "busy" "core_busy" "sample_busy" "done" "winner"
    "score_write" "score_index" "score" "tape_read" "tape_addr" "tape_write_data"
    "response_kind" "response_low" "response_high" "response_crc" "tx_byte" "tx_ready"
    ("tx" . "byte_valid_i") ("tx" . "byte_i")
    ("rx" . "state_q") ("rx" . "counter_q") ("rx" . "bit_q") ("rx" . "shift_q")
    ("rx" . "serial_meta_q") ("rx" . "serial_sync_q")
    ("tx" . "busy_q") ("tx" . "shift_q") ("tx" . "counter_q") ("tx" . "bit_q")
    ("tape_ram" . "CEA") ("tape_ram" . "CEB")
    ("tape_ram" . "ADA") ("tape_ram" . "ADB") ("tape_ram" . "DI") ("tape_ram" . "DO")
    ("core" . "pc") ("core" . "age") ("core" . "pos") ("core" . "last_q")
    ("core" . "ell") ("core" . "ii") ("core" . "jj") ("core" . "kk")
    ("core" . "result") ("core" . "fault") ("core" . "live") ("core" . "store")
    ("sampler" . "phase") ("sampler" . "row") ("sampler" . "maximum")
    ("sampler" . "row_data") ("sampler" . "difference") ("sampler" . "mass")
    ("sampler" . "total") ("sampler" . "prefix") ("sampler" . "selected")
    ("sampler" . "state_lo") ("sampler" . "state_hi") ("sampler" . "seed_lo") ("sampler" . "seed_hi")
    ("sampler" . "draw_bits") ("sampler" . "target_work") ("sampler" . "bit_index")))

(defun s03-source-probes (paths index moddb aliases)
  (declare (xargs :mode :program :stobjs (moddb aliases)))
  (if (endp paths) (mv nil nil)
    (b* ((path (car paths))
         ((mv err wire wire-index bitsel) (moddb-path->wireidx/decl path index moddb))
         ((when (or err bitsel (zp (wire->width wire))))
          (mv (list path err bitsel) nil))
         (rhs (lhs->svex-zero (lhs-concat (wire->width wire) (get-alias wire-index aliases) nil)))
         ((mv err rest) (s03-source-probes (cdr paths) index moddb aliases)))
      (mv err (acons (make-svar :name path) rhs rest)))))

(defun s03-compile-service (state moddb aliases)
  (declare (xargs :mode :program :stobjs (state moddb aliases)))
  (b* (((mv (vl::vl-loadresult source) state) (vl::vl-load *s03-source-loadconfig*))
       ((mv err board & bad)
        (vl::vl-design->sv-design "stories260k_board" source.design (vl::make-vl-simpconfig)))
       ((when (or err (vl::vl-design->mods bad)))
        (mv (list :elaboration err) nil state moddb aliases))
       (name (cdr (assoc-equal "service" (module->insts *s03-boundary*))))
       ((unless (equal (cdr (assoc-equal name (design->modalist board))) *s03-service*))
        (mv :different-service nil state moddb aliases))
       ((mv err comb next constraints & & & moddb aliases)
        (svex-design-compile (change-design board :top name) :verbosep nil))
       ((when (or err constraints))
        (mv (list :compile err constraints) nil state moddb aliases))
       (index (moddb-modname-get-index name moddb))
       ((mv err probes) (s03-source-probes *s03-service-contacts* index moddb aliases))
       ((when err) (mv (list :probe err) nil state moddb aliases))
       (observed (with-fast-alist comb (svex-alist-compose probes comb)))
       (free (set::difference (set::union (svex-alist-vars comb) (svex-alist-vars next))
                              (set::mergesort (svex-alist-keys next))))
       ((unless (and (no-duplicatesp-equal (svex-alist-keys next))
                     (no-duplicatesp-equal (svex-alist-keys observed))))
        (mv :duplicate-delay-or-probe nil state moddb aliases))
       (data (hons-copy (list next observed free)))
       ((mv root table count reversed) (s14-pack-object data nil 0 nil))
       (- (fast-alist-free table))
       (entries (reverse reversed))
       ((unless (hons-equal data (s14-unpack-object entries nil 0 root)))
        (mv :round-trip nil state moddb aliases))
       (- (cw "Fit03 service has ~x0 assignments, ~x1 delays, ~x2 probes and ~x3 free inputs (~x4 distinct conses).~%"
              (len comb) (len next) (len probes) (len free) count)))
    (mv nil (list entries root) state moddb aliases)))

(defun s03-service-event (state)
  (declare (xargs :mode :program :stobjs state))
  (with-local-stobj moddb
    (mv-let (err result state moddb)
      (with-local-stobj aliases
        (mv-let (err result state moddb aliases) (s03-compile-service state moddb aliases)
          (mv err result state moddb)))
      (if err (er soft 's03-service-event "Fit03 source-machine construction failed: ~x0" err)
        (value `(defconst *s03-machine* (s14-unpack-object ',(car result) nil 0 ',(cadr result))))))))

(make-event (s03-service-event state))

(defun s03-service-half (prior level rst rx configuration)
  (let ((env (list* (cons "clk" level) (cons "rst_n" rst) (cons "uart_rx" rx)
                    (append configuration prior))))
    (with-fast-alist env
      (mv (svex-alist-eval (car *s03-machine*) env)
          (svex-alist-eval (cadr *s03-machine*) env)))))

(defun s03-service-rise (prior pins configuration)
  (b* (((mv low pre) (s03-service-half prior 0 (car pins) (cadr pins) configuration))
       ((mv high post) (s03-service-half low 1 (car pins) (cadr pins) configuration)))
    (mv high pre post)))

(defun s03-service-trace (prior history configuration)
  (if (endp history) nil
    (b* (((mv next pre post) (s03-service-rise prior (car history) configuration)))
      (cons (list pre post) (s03-service-trace next (cdr history) configuration)))))

(defthm stories260k-fit03-source-trace-records-each-edge
  (equal (len (s03-service-trace prior history configuration)) (len history))
  :hints (("Goal" :induct (s03-service-trace prior history configuration)
           :in-theory (disable s03-service-rise))))
