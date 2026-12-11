(in-package "SV")
(include-book "source-pre-head-cache-flat-address"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-core-parked-during-sampling"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defconst *s03-head-cache-strobe-names* '("kc_re" "kc_we" "vc_re" "vc_we")))
(local (defconst *s03-head-cache-strobe-paths* (s260-core-port-paths *s03-head-cache-strobe-names*)))
(local (defconst *s03-head-cache-strobe-expressions*
  (s260-source-control-expressions *s03-head-cache-strobe-names* (s14-settle '(("op" 4)) nil))))

(local (defthmd s03-the-four-head-cache-strobe-expressions-match-the-source-low-probe
  (s03-pre-probe-cut-p *s260-access-locals* *s03-pre-head-bank-strobe-input-paths*
                      *s03-head-cache-strobe-paths* *s03-head-cache-strobe-expressions*)
  :hints (("Goal"
           :in-theory (union-theories '((:e s03-pre-probe-cut-p)) (theory 'minimal-theory))))))

(local (defthmd s03-both-logit-program-counters-disable-the-four-cache-strobes-in-the-checked-cut
  (and (s03-four-state-list-equal-p
         (s260-specialize-expressions *s03-head-cache-strobe-expressions* '(("pc" . 98))) '(0 0 0 0))
       (s03-four-state-list-equal-p
         (s260-specialize-expressions *s03-head-cache-strobe-expressions* '(("pc" . 99))) '(0 0 0 0)))
  :hints (("Goal"
           :in-theory (union-theories '((:e s03-four-state-list-equal-p) (:e s260-specialize-expressions))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-logit-head-never-reads-or-writes-either-cache-bank
  (implies (or (equal pc 98) (equal pc 99))
    (equal (svexlist-eval *s03-head-cache-strobe-expressions* (s260-access-evaluation-env pc age live store))
           '(0 0 0 0)))
  :hints (("Goal"
           :use (s03-both-logit-program-counters-disable-the-four-cache-strobes-in-the-checked-cut
                 s260-access-env-pc-agrees
                 (:instance s03-four-state-list-equal-denotes
                            (xs (s260-specialize-expressions *s03-head-cache-strobe-expressions* (list (cons "pc" pc))))
                            (ys '(0 0 0 0)) (env (s260-access-evaluation-env pc age live store)))
                 (:instance s260-specialized-expressions-denote
                            (xs *s03-head-cache-strobe-expressions*) (bindings (list (cons "pc" pc)))
                            (env (s260-access-evaluation-env pc age live store))))
           :in-theory (union-theories '(svexlist-eval-of-cons svexlist-eval-nil svex-eval-of-quoted
                                        (:e svar-p) (:e svex-kind) (:e svex-quote->val) (:e natp)
                                        (:e s260-specialize-expressions))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-two-head-cache-port-enables-are-the-projected-bank-strobes
  (implies (equal (s03-measured-paths *s03-head-cache-strobe-paths* pre) '(0 0 0 0))
    (and (equal (car (s03-pre-head-cache-controls bank pre)) 0)
         (equal (caddr (s03-pre-head-cache-controls bank pre)) 0)))
  :hints (("Goal"
           :cases ((eq bank :kc))
           :in-theory (e/d (s03-pre-head-cache-controls s260-array-port-paths
                            s260-port-values s03-measured-paths len take nth cons-equal)
                           (svex-env-lookup))
           :do-not-induct t))))

(local (defthmd s03-the-head-cache-strobes-use-the-four-measured-control-inputs
  (equal (pairlis$ *s260-access-locals* (s03-measured-paths *s03-pre-head-bank-strobe-input-paths* pre))
         (s260-access-evaluation-env (s03-head-contact "pc" pre)
                                     (s03-head-contact "age" pre)
                                     (s03-head-contact "live" pre)
                                     (s03-head-contact "store" pre)))
  :hints (("Goal"
           :in-theory (e/d (s03-head-contact s03-measured-paths s260-access-evaluation-env)
                           (svex-env-lookup))))))

(defthmd s03-the-measured-logit-head-disables-both-cache-banks-on-the-source-edge
  (b* (((mv & pre &) (s03-work-edge env))
       ((list re & we &) (s03-pre-head-cache-controls bank pre)))
    (implies (or (equal (s03-head-contact "pc" pre) 98)
                 (equal (s03-head-contact "pc" pre) 99))
      (and (equal re 0) (equal we 0))))
  :hints (("Goal"
           :use (s03-the-four-head-cache-strobe-expressions-match-the-source-low-probe
                 (:instance s03-checked-pre-probe-cut-denotes-observed-values
                            (locals *s260-access-locals*) (inputs *s03-pre-head-bank-strobe-input-paths*)
                            (outputs *s03-head-cache-strobe-paths*) (expressions *s03-head-cache-strobe-expressions*))
                 (:instance s03-the-head-cache-strobes-use-the-four-measured-control-inputs
                            (pre (mv-nth 1 (s03-work-edge env))))
                 (:instance s03-the-logit-head-never-reads-or-writes-either-cache-bank
                            (pc (s03-head-contact "pc" (mv-nth 1 (s03-work-edge env))))
                            (age (s03-head-contact "age" (mv-nth 1 (s03-work-edge env))))
                            (live (s03-head-contact "live" (mv-nth 1 (s03-work-edge env))))
                            (store (s03-head-contact "store" (mv-nth 1 (s03-work-edge env)))))
                 (:instance s03-the-two-head-cache-port-enables-are-the-projected-bank-strobes
                            (pre (mv-nth 1 (s03-work-edge env)))))
           :in-theory (theory 'minimal-theory)
           :do-not-induct t)))

(defthm stories260k-fit03-every-physical-cache-data-bit-holds-on-each-logit-head-clock
  (b* ((common (s260-source-configuration))
       ((mv & pre &) (s03-work-edge (s03-source-edge-environment prior pin common)))
       ((mv after & &) (s03-configured-source-edge prior pin common)))
    (implies (and (member-equal bank '(:kc :vc)) (unsigned-byte-p 15 address) (unsigned-byte-p 4 bit)
                  (or (equal (s03-head-contact "pc" pre) 98)
                      (equal (s03-head-contact "pc" pre) 99)))
      (equal (s03-cache-flat-saved-bit bank address bit after)
             (s03-cache-flat-saved-bit bank address bit prior))))
  :hints (("Goal"
           :use ((:instance s03-the-measured-logit-head-disables-both-cache-banks-on-the-source-edge
                            (env (s03-source-edge-environment prior pin (s260-source-configuration))))
                 (:instance stories260k-fit03-a-cache-clock-frames-other-flat-addresses-and-reads-the-old-addressed-bit (pins pin)))
           :in-theory (union-theories '((:e bitp) (:e equal)) (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
