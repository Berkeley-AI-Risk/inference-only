(in-package "SV")
(include-book "source-tape-core-busy"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-tape-write-frame"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

; An accepted STEP may read a full 128-token context and append its result
; at the next backing RAM address. The resulting 129-token tape is closed
; to another APPEND or STEP, independently of the partially received bytes.
(local (defconst *s03-after-capacity-paths* '("append_ok" ("tape_ram" . "CEA") "start")))

(local (defconst *s03-after-capacity-expressions*
  (let* ((ports (s14-symbolic-wires *s03-busy-tape-write-inputs*))
         (drivers (s03-settle-service-drivers '(("busy" 1) ("start" 1)) ports)))
    (append *s03-busy-tape-write-expressions* (s14-rhs-list '(("start" 1)) drivers)))))

(local (defthmd s03-the-after-capacity-cut-denotes-the-compiled-tape-and-launch-gates
  (s03-pre-probe-cut-p *s03-busy-tape-write-inputs* *s03-busy-tape-write-inputs*
                       *s03-after-capacity-paths* *s03-after-capacity-expressions*)
  :hints (("Goal" :in-theory (union-theories '((:e s03-pre-probe-cut-p)) (theory 'minimal-theory))))))

(local (defthmd s03-length-129-and-no-completion-force-all-three-physical-gates-low
  (equal (s260-specialize-expressions *s03-after-capacity-expressions* '(("length" . 129) ("done" . 0)))
         '(0 0 0))
  :hints (("Goal" :in-theory (union-theories '((:e s260-specialize-expressions)) (theory 'minimal-theory))))))

(local (defthmd s03-the-after-capacity-cut-agrees-with-the-physical-length-and-done
  (let ((inputs (pairlis$ *s03-busy-tape-write-inputs* (s03-measured-paths *s03-busy-tape-write-inputs* pre))))
    (implies (and (equal (svex-env-lookup "length" pre) 129) (equal (svex-env-lookup "done" pre) 0))
      (s260-binding-agrees-p '(("length" . 129) ("done" . 0)) inputs)))
  :hints (("Goal"
           :in-theory (e/d (s03-measured-paths pairlis$ svex-env-lookup-of-cons-split
                            s260-binding-agrees-p 4vec-fix-of-4vec 4vec-p-of-svex-env-lookup)
                           (svex-env-lookup))))))

(defthm stories260k-fit03-at-length-129-the-measured-append-write-and-launch-gates-hold-low-until-another-completion
  (let ((pre (mv-nth 1 (s03-work-edge env))))
    (implies (and (equal (svex-env-lookup "length" pre) 129) (equal (svex-env-lookup "done" pre) 0))
      (equal (s03-measured-paths '("append_ok" ("tape_ram" . "CEA") "start") pre) '(0 0 0))))
  :hints (("Goal"
           :use (s03-the-after-capacity-cut-denotes-the-compiled-tape-and-launch-gates
                 (:instance s03-the-after-capacity-cut-agrees-with-the-physical-length-and-done
                            (pre (mv-nth 1 (s03-work-edge env))))
                 (:instance s03-checked-pre-probe-cut-denotes-observed-values
                            (locals *s03-busy-tape-write-inputs*) (inputs *s03-busy-tape-write-inputs*)
                            (outputs *s03-after-capacity-paths*) (expressions *s03-after-capacity-expressions*))
                 (:instance s260-specialized-expressions-denote
                            (xs *s03-after-capacity-expressions*) (bindings '(("length" . 129) ("done" . 0)))
                            (env (pairlis$ *s03-busy-tape-write-inputs*
                                          (s03-measured-paths *s03-busy-tape-write-inputs* (mv-nth 1 (s03-work-edge env)))))))
           :in-theory (union-theories '(s03-length-129-and-no-completion-force-all-three-physical-gates-low
                                        (:e svexlist-eval) (:e svex-kind) (:e svex-quote->val)
                                        svexlist-eval-of-cons svexlist-eval-nil svex-eval-of-quoted)
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)

(local (defthmd s03-a-low-observed-tape-write-gate-means-the-actual-primitive-is-not-writing
  (implies (equal (s03-measured-paths '("append_ok" ("tape_ram" . "CEA") "start") pre) '(0 0 0))
    (equal (svex-env-lookup "we" (s03-measured-tape-primitive-inputs pre)) 0))
  :hints (("Goal"
           :in-theory (enable s03-measured-paths s03-measured-tape-primitive-inputs svex-env-lookup svex-env-fix)))))

(defthm stories260k-fit03-without-a-completion-the-configured-clock-frames-every-word-of-a-129-token-logical-tape
  (b* ((env (s03-source-edge-environment prior pins (s260-source-configuration)))
       ((mv next & &) (s03-configured-source-edge prior pins (s260-source-configuration)))
       (work-pre (mv-nth 1 (s03-work-edge env))))
    (implies (and (bitp (car pins)) (bitp (cadr pins)) (equal (len tape) 129)
                  (equal (svex-env-lookup "length" work-pre) 129)
                  (equal (svex-env-lookup "done" work-pre) 0)
                  (s03-saved-tape-matches-logical-tape-p tape prior))
      (s03-saved-tape-matches-logical-tape-p tape next)))
  :hints (("Goal"
           :expand ((:free (next) (s03-saved-tape-matches-logical-tape-p tape next)))
           :use ((:instance stories260k-fit03-at-length-129-the-measured-append-write-and-launch-gates-hold-low-until-another-completion
                            (env (s03-source-edge-environment prior pins (s260-source-configuration))))
                 (:instance s03-a-low-observed-tape-write-gate-means-the-actual-primitive-is-not-writing
                            (pre (mv-nth 1 (s03-trained-work-edge prior pins))))
                 (:instance stories260k-fit03-a-configured-edge-with-the-write-port-low-frames-the-physical-tape-regardless-of-read-controls
                            (probe (s03-saved-tape-matches-logical-tape-p-witness
                                     tape (mv-nth 0 (s03-configured-source-edge prior pins (s260-source-configuration))))))
                 (:instance s03-saved-tape-matches-logical-tape-p-necc
                            (saved prior)
                            (probe (s03-saved-tape-matches-logical-tape-p-witness
                                     tape (mv-nth 0 (s03-configured-source-edge prior pins (s260-source-configuration)))))))
           :in-theory (union-theories '(s03-trained-work-edge unsigned-byte-p integer-range-p natp (:e expt))
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
