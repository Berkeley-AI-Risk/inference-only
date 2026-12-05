(in-package "SV")
(include-book "native-machine" :dir :fit14-accepted
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "fitted-machine-inputs"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(local (acl2::set-slow-alist-action nil))

(defun ts-retain-observed-state (seq seen)
  (if (endp seq) nil
    (if (hons-get (caar seq) seen)
        (cons (car seq) (ts-retain-observed-state (cdr seq) seen))
      (ts-retain-observed-state (cdr seq) seen))))

(defun ts-machine-table (state moddb aliases)
  (declare (xargs :mode :program :stobjs (state moddb aliases)))
  (b* (((mv (vl::vl-loadresult src) state)
        (vl::vl-load (vl::make-vl-loadconfig :start-files '("mapped.v" "native-primitives.sv")
                      :search-path '(".") :include-dirs '(".")
                      :defines (vl::vl-make-initial-defines '("SYNTHESIS")))))
       ((mv error board & bad)
        (vl::vl-design->sv-design "stories260k_board" src.design (vl::make-vl-simpconfig)))
       ((when (or error (vl::vl-design->mods bad))) (mv :cannot-elaborate board state moddb aliases))
       (service (change-design board :top "stories260k_service"))
       ((mv error comb seq constraints & & & moddb aliases) (svex-design-compile service :verbosep nil))
       ((when (or error constraints)) (mv :cannot-compile error state moddb aliases))
       (index (moddb-modname-get-index (design->top service) moddb))
       ((mv error probes) (s14-named-port-probes acl2::*ts-machine-contacts* index moddb aliases))
       ((when error) (mv :cannot-bind-probe error state moddb aliases))
       (probes (with-fast-alist comb (s14-composed-probes probes comb)))
       (params (s14-static-key-env acl2::*ts-machine-static*))
       ((mv seen inputs)
        (with-fast-alist seq
          (s14-circuit-dependencies (svex-alist-vars probes) nil seq nil)))
       (free (with-fast-alist params (s14-require-known inputs params)))
       ((unless (and (set-equiv free '("uart_rx_d" "service_rst_n" "core_clk"))
                     (no-duplicatesp-equal (strip-cars probes))))
        (mv :unexpected-external-inputs free state moddb aliases))
       (state-equations (ts-retain-observed-state seq seen))
       (- (cw "Sampled fitted service has ~x0 observable state equations, ~x1 contacts, ~x2 dependencies, inputs ~x3.~%"
              (len state-equations) (len probes) (len seen) free))
       (- (fast-alist-free seen))
       (table (hons-copy (list state-equations probes params)))
       ((mv root pool & entries) (s14-pack-object table nil 0 nil))
       (- (fast-alist-free pool))
       (entries (reverse entries))
       ((unless (hons-equal (s14-unpack-object entries nil 0 root) table))
        (mv :compiled-table-round-trip-failed nil state moddb aliases)))
    (mv nil (list entries root) state moddb aliases)))

(defun ts-local-machine-table (state)
  (declare (xargs :mode :program :stobjs state))
  (with-local-stobj moddb
    (mv-let (error data state moddb)
      (with-local-stobj aliases
        (mv-let (error data state moddb aliases)
          (ts-machine-table state moddb aliases)
          (mv error data state moddb)))
      (mv error data state))))

(make-event
 (b* (((mv error packed state) (ts-local-machine-table state))
      ((when error) (er soft 'ts-machine-table "Sampled fitted machine failed: ~x0 ~x1" error packed)))
   (value `(defconst *ts-fitted-machine* (s14-unpack-object ',(car packed) nil 0 ',(cadr packed))))))

(defund ts-machine-tables () *ts-fitted-machine*)

(defun ts-machine-cold (powerup)
  (s14-native-cold-keys (svex-alist-keys (car (ts-machine-tables))) powerup))

(defun ts-machine-half-clock (prior level reset rx)
  (let ((env (list* (cons "core_clk" level) (cons "service_rst_n" reset) (cons "uart_rx_d" rx)
                    (append (caddr (ts-machine-tables)) prior))))
    (with-fast-alist env
      (mv (svex-alist-eval (car (ts-machine-tables)) env)
          (svex-alist-eval (cadr (ts-machine-tables)) env)))))

(defun ts-machine-rise (prior pins)
  (b* (((mv low pre) (ts-machine-half-clock prior 0 (car pins) (cadr pins)))
       ((mv high post) (ts-machine-half-clock low 1 (car pins) (cadr pins))))
    (mv high pre post)))
