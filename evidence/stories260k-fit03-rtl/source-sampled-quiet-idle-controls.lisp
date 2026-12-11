(in-package "SV")
(include-book "source-sampled-idle-transmit-deadline"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "std/lists/take" :dir :system))
(local (include-book "std/lists/nth" :dir :system))

(local (defthmd s03-the-idle-decoder-header-gives-defined-zero-busy-and-done-contacts
  (implies (s03-physical-packet-header-state-p pre partial wait length 0 0 0 0)
    (equal (s03-measured-paths '("rst_n" "core_busy" "sample_busy" "done") pre) '(1 0 0 0)))
  :hints (("Goal"
           :in-theory (union-theories '(s03-physical-packet-header-state-p s03-measured-paths
                                        car-cons cdr-cons cons-equal (:e endp) (:e svar))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(local (defthmd s03-the-observable-decoder-projection-retains-the-four-physical-command-strobes
  (let ((effects (s03-packet-observable-effects (s03-measured-paths *s03-packet-output-paths* pre))))
    (equal (list (nth 1 effects) (nth 2 effects) (nth 3 effects) (nth 4 effects))
           (s03-measured-paths '("clear" "append_ok" "start" "seed_write") pre)))
  :hints (("Goal"
           :in-theory (union-theories '(s03-packet-observable-effects s03-measured-paths take binary-append nth
                                        cons-equal car-cons cdr-cons (:e equal) (:e endp) (:e zp)
                                        (:e binary-+) (:e svar))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defthmd s03-the-matched-idle-decoder-with-no-reference-command-has-no-physical-command-strobes
  (b* ((env (s03-source-edge-environment prior pins common))
       ((mv & pre &) (s03-work-edge env))
       ((mv & configured &) (s03-configured-source-edge prior pins common))
       (receiver (s03-receiver-state prior))
       (rx (acl2::tp-get :rx sampled))
       (partial (acl2::tp-get :partial sampled))
       (wait (acl2::tp-get :wait sampled))
       (length (len (acl2::tp-get :tape sampled)))
       ((mv packet & &) (acl2::ts-parse (nth 6 rx) partial wait))
       (actions (s03-reference-packet-command-effects packet length 0 0 0 0)))
    (implies (and (equal (car pins) 1) (s14-rxp receiver) (equal (s14-rx-decode receiver) rx)
                  (s03-physical-packet-header-state-p configured partial physical-wait length 0 0 0 0)
                  (implies (equal (cadr partial) 3) (equal physical-wait wait))
                  (equal (nth 1 actions) 0) (equal (nth 2 actions) 0)
                  (equal (nth 3 actions) 0) (equal (nth 4 actions) 0))
      (and (equal (s260-pin "rst_n" pre) 1)
           (equal (s260-pin "core_busy" pre) 0) (equal (s260-pin "sample_busy" pre) 0)
           (equal (s260-pin "done" pre) 0) (equal (s260-pin "clear" pre) 0)
           (equal (s260-pin "append_ok" pre) 0) (equal (s260-pin "start" pre) 0)
           (equal (s260-pin "seed_write" pre) 0))))
  :hints (("Goal"
           :use ((:instance s03-the-idle-decoder-header-gives-defined-zero-busy-and-done-contacts
                            (pre (mv-nth 1 (s03-configured-source-edge prior pins common)))
                            (partial (acl2::tp-get :partial sampled)) (wait physical-wait)
                            (length (len (acl2::tp-get :tape sampled))))
                 (:instance s03-the-physical-packet-clock-matches-reference-actions-with-the-wait-invariant-only-for-settings
                            (partial (acl2::tp-get :partial sampled))
                            (reference-wait (acl2::tp-get :wait sampled)) (length (len (acl2::tp-get :tape sampled)))
                            (core-busy 0) (sampler-busy 0) (done 0) (winner 0))
                 (:instance s03-the-observable-decoder-projection-retains-the-four-physical-command-strobes
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                 (:instance stories260k-fit03-work-observer-preserves-measured-contacts-on-both-clock-phases
                            (paths *s03-packet-output-paths*) (env (s03-source-edge-environment prior pins common)))
                 (:instance stories260k-fit03-work-observer-preserves-measured-contacts-on-both-clock-phases
                            (paths '("rst_n" "core_busy" "sample_busy" "done"))
                            (env (s03-source-edge-environment prior pins common))))
           :in-theory (union-theories '(s03-configured-source-edge s03-measured-paths s260-pin
                                        cons-equal car-cons cdr-cons (:e endp) (:e svar)
                                        (:e s03-known-measured-paths-p))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
