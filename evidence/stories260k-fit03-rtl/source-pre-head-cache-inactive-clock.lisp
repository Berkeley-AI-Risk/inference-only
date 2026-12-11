(in-package "SV")
(include-book "source-pre-head-cache-flat-address"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-core-parked-during-sampling"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defconst *s03-cache-strobe-names* '("kc_re" "kc_we" "vc_re" "vc_we")))
(local (defconst *s03-cache-strobe-paths* (s260-core-port-paths *s03-cache-strobe-names*)))
(local (defconst *s03-cache-strobe-expressions*
  (s260-source-control-expressions *s03-cache-strobe-names* (s14-settle '(("op" 4)) nil))))

(local (defthmd s03-the-four-cache-strobe-expressions-match-the-source-low-probe
  (s03-pre-probe-cut-p *s260-access-locals* *s03-pre-head-bank-strobe-input-paths*
                      *s03-cache-strobe-paths* *s03-cache-strobe-expressions*)
  :hints (("Goal"
           :in-theory (union-theories '((:e s03-pre-probe-cut-p)) (theory 'minimal-theory))))))

(local (defthmd s03-zero-live-and-store-disable-four-cache-strobes-in-the-checked-cut
  (s03-four-state-list-equal-p
    (s260-specialize-expressions *s03-cache-strobe-expressions* '(("live" . 0) ("store" . 0)))
    '(0 0 0 0))
  :hints (("Goal"
           :in-theory (union-theories '((:e s03-four-state-list-equal-p) (:e s260-specialize-expressions))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-a-cache-strobe-environment-with-zero-live-and-store-agrees-with-the-specialization
  (s260-binding-agrees-p '(("live" . 0) ("store" . 0))
                          (s260-access-evaluation-env pc age 0 0))
  :hints (("Goal" :in-theory (enable s260-access-evaluation-env s260-binding-agrees-p
                                    svex-env-lookup svex-env-fastlookup)))))

(local (defthmd s03-neither-cache-bank-can-read-or-write-with-zero-live-and-store
  (equal (svexlist-eval *s03-cache-strobe-expressions* (s260-access-evaluation-env pc age 0 0))
         '(0 0 0 0))
  :hints (("Goal"
           :use (s03-zero-live-and-store-disable-four-cache-strobes-in-the-checked-cut
                 s03-a-cache-strobe-environment-with-zero-live-and-store-agrees-with-the-specialization
                 (:instance s03-four-state-list-equal-denotes
                            (xs (s260-specialize-expressions *s03-cache-strobe-expressions* '(("live" . 0) ("store" . 0))))
                            (ys '(0 0 0 0)) (env (s260-access-evaluation-env pc age 0 0)))
                 (:instance s260-specialized-expressions-denote
                            (xs *s03-cache-strobe-expressions*)
                            (bindings '(("live" . 0) ("store" . 0)))
                            (env (s260-access-evaluation-env pc age 0 0))))
           :in-theory (union-theories '(svexlist-eval-of-cons svexlist-eval-nil svex-eval-of-quoted
                                        (:e svar-p) (:e svex-kind) (:e svex-quote->val))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-the-two-cache-port-enables-are-the-projected-bank-strobes
  (implies (equal (s03-measured-paths *s03-cache-strobe-paths* pre) '(0 0 0 0))
    (and (equal (car (s03-pre-head-cache-controls bank pre)) 0)
         (equal (caddr (s03-pre-head-cache-controls bank pre)) 0)))
  :hints (("Goal"
           :cases ((eq bank :kc))
           :in-theory (e/d (s03-pre-head-cache-controls s260-array-port-paths
                            s260-port-values s03-measured-paths len take nth cons-equal)
                           (svex-env-lookup))
           :do-not-induct t))))

(local (defthmd s03-the-cache-strobes-use-the-four-measured-control-inputs
  (equal (pairlis$ *s260-access-locals* (s03-measured-paths *s03-pre-head-bank-strobe-input-paths* pre))
         (s260-access-evaluation-env (s03-head-contact "pc" pre)
                                     (s03-head-contact "age" pre)
                                     (s03-head-contact "live" pre)
                                     (s03-head-contact "store" pre)))
  :hints (("Goal"
           :in-theory (e/d (s03-head-contact s03-measured-paths s260-access-evaluation-env)
                           (svex-env-lookup))))))

(defthmd s03-zero-measured-live-and-store-disable-both-cache-banks-on-the-source-edge
  (b* (((mv & pre &) (s03-work-edge env))
       ((list re & we &) (s03-pre-head-cache-controls bank pre)))
    (implies (and (equal (s03-head-contact "live" pre) 0)
                  (equal (s03-head-contact "store" pre) 0))
      (and (equal re 0) (equal we 0))))
  :hints (("Goal"
           :use (s03-the-four-cache-strobe-expressions-match-the-source-low-probe
                 (:instance s03-checked-pre-probe-cut-denotes-observed-values
                            (locals *s260-access-locals*) (inputs *s03-pre-head-bank-strobe-input-paths*)
                            (outputs *s03-cache-strobe-paths*) (expressions *s03-cache-strobe-expressions*))
                 (:instance s03-the-cache-strobes-use-the-four-measured-control-inputs
                            (pre (mv-nth 1 (s03-work-edge env))))
                 (:instance s03-neither-cache-bank-can-read-or-write-with-zero-live-and-store
                            (pc (s03-head-contact "pc" (mv-nth 1 (s03-work-edge env))))
                            (age (s03-head-contact "age" (mv-nth 1 (s03-work-edge env)))))
                 (:instance s03-the-two-cache-port-enables-are-the-projected-bank-strobes
                            (pre (mv-nth 1 (s03-work-edge env)))))
           :in-theory (theory 'minimal-theory)
           :do-not-induct t)))

(defthm stories260k-fit03-all-cache-data-bits-hold-on-a-source-clock-with-live-and-store-disabled
  (b* ((common (s260-source-configuration))
       ((mv & pre &) (s03-work-edge (s03-source-edge-environment prior pin common)))
       ((mv after & &) (s03-configured-source-edge prior pin common)))
    (implies (and (member-equal bank '(:kc :vc)) (unsigned-byte-p 15 address) (unsigned-byte-p 4 bit)
                  (equal (s03-head-contact "live" pre) 0)
                  (equal (s03-head-contact "store" pre) 0))
      (equal (s03-cache-flat-saved-bit bank address bit after)
             (s03-cache-flat-saved-bit bank address bit prior))))
  :hints (("Goal"
           :use ((:instance s03-zero-measured-live-and-store-disable-both-cache-banks-on-the-source-edge
                            (env (s03-source-edge-environment prior pin (s260-source-configuration))))
                 (:instance stories260k-fit03-a-cache-clock-frames-other-flat-addresses-and-reads-the-old-addressed-bit (pins pin)))
           :in-theory (union-theories '((:e bitp) (:e equal)) (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
