(in-package "SV")

; These formulas serve as the replay's independent specifications.
; ACL2 compares them with the actual exported events in the loaded world.
(acl2::fit14-check-world stories260k-rtl-inference-only
  '(implies (acl2::tp-pins-p history)
            (let ((observed (s260-observed-from-reset history powerup)))
              (and (consp observed)
                   (equal (car observed) '(((:uart-tx . 1)) ((:reset))))
                   (acl2::tp-v2-matches history (cdr observed) 1
                                        (s260-trained-tensors) (acl2::tp-reset))))))

(acl2::fit14-check-world stories260k-rtl-post-reset-physical-tx-and-ordered-effects-follow-the-reference
  '(b* ((rom (s260-trained-tensors)) (initial (acl2::tp-reset))
        (observed (s260-observed-from-reset history powerup)))
     (implies (acl2::tp-pins-p history)
              (and (equal (cdr (s260-driven-tx-pins (s260-tx-line
                                                     (s260-configured-run-from-reset history powerup))))
                          (s260-reference-tx-pins history 1 rom initial))
                   (s260-reference-effects-match history (cdr observed) 1 rom initial)))))

(acl2::fit14-check-world stories260k-rtl-board-inference-only-from-the-first-reset-edge
  '(b* ((boundary (s260-rtl-boundary-from-initial-phase fall-first before-button before-lock))
        (pins (s260-rtl-service-pins rows boundary))
        (observed (s260-observed-board-trace rows fall-first before-button before-lock powerup)))
     (implies (and (s260-rtl-raw-history-p rows) (bitp before-button) (bitp before-lock))
              (and (acl2::tp-v2-matches pins observed 0 (s260-trained-tensors) state0)
                   (implies (consp rows)
                            (equal (car observed) '(((:uart-tx . 1)) ((:reset)))))))))

(acl2::fit14-check-world stories260k-rtl-all-mutable-memory-writes-have-observed-ports
  '(let ((ports (s260-observed-memory-write-ports))
         (next (car (s260-machine)))
         (fixed (s260-path-keys *s260-fixed-input-paths*))
         (contacts (svex-alist-keys (s260-instrumented-ports))))
    (and (equal (len ports) 79)
         (no-duplicatesp-equal (strip-cars ports))
         (set-equiv (s260-mutable-memory-keys *s260-declared-memory-keys* next fixed)
                    (strip-cars ports))
         (set-equiv (s260-indexed-memory-keys *s260-declared-memory-keys* next)
                    (strip-cars ports))
         (subsetp-equal (s260-path-keys (s260-write-contacts ports)) contacts))))

(in-package "ACL2")

(assert-event
 (equal (global-val 'ttags-seen (w state))
        '((:vl-optimize (:system . "centaur/vl/util/print.lisp")
                         (:system . "centaur/vl/loader/preprocessor/top.lisp")
                         (:system . "centaur/vl/util/echars.lisp"))
          (:cw-unformatted (:system . "centaur/vl/util/cw-unformatted.lisp"))
          (:open-output-channel! (:system . "centaur/vl/util/print.lisp"))
          (:fast-cat (:system . "std/strings/fast-cat.lisp"))
          (:memory-mgmt (:system . "centaur/misc/memory-mgmt.lisp"))
          (:vl-gc (:system . "centaur/vl/util/gc.lisp"))
          (:sneaky-load (:system . "centaur/misc/sneaky-load.lisp"))
          (:quicklisp (:system . "quicklisp/cl-fad.lisp")
                      (:system . "quicklisp/base.lisp")
                      (:system . "quicklisp/uiop.lisp"))
          (:oslib (:system . "oslib/getpid.lisp")
                  (:system . "oslib/ls.lisp")
                  (:system . "oslib/file-types.lisp")
                  (:system . "oslib/dirname.lisp"))
          (:quicklisp.osicat (:system . "quicklisp/osicat.lisp"))
          (:fast-alist-pop (:system . "centaur/misc/fast-alist-pop.lisp"))
          (:fast-cons-memo (:system . "centaur/misc/fast-cons-memo.lisp"))
          (:aig-vars (:system . "centaur/aig/aig-vars-fast.lisp"))
          (:quicklisp.shellpool (:system . "quicklisp/shellpool.lisp"))
          (:tshell (:system . "centaur/misc/tshell.lisp"))
          (:satlink (:system . "centaur/satlink/top.lisp"))
          (:swap-elab-mods (:system . "centaur/sv/mods/moddb.lisp")))))
