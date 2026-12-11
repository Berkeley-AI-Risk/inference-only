(in-package "SV")
(include-book "source-sampled-saved-counters"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-service-clear-control"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reference-sampled-preterminal-command-state"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(include-book "source-sampled-reset-state"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthmd s03-the-sampler-tape-counter-inputs-come-from-the-related-saved-tape-counters
  (b* (((mv & pre &) (s03-configured-source-edge prior pins common)))
    (implies (s03-service-command-state-matches-reference-p prior sampled)
      (and (equal (s260-pin "length" pre) (len (acl2::tp-get :tape sampled)))
           (equal (s260-pin "cached" pre) (nfix (acl2::tp-get :cached sampled))))))
  :hints (("Goal"
           :use (stories260k-fit03-parser-prefix-and-tape-counters-project-the-actual-prior-and-next-saved-state)
           :in-theory (union-theories '(s03-configured-source-edge s03-service-command-state-matches-reference-p
                                        s03-measured-paths s260-pin nth car-cons cdr-cons
                                        (:e binary-+) (:e endp) (:e svar) (:e zp))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-the-sampling-packet-reference-actions-disable-clear-and-append-when-clear-is-absent
  (implies (not (acl2::s03-sampled-reference-clear-frame-p packet))
    (and (equal (nth 1 (s03-reference-packet-command-effects packet length 0 1 0 0)) 0)
         (equal (nth 2 (s03-reference-packet-command-effects packet length 0 1 0 0)) 0)))
  :hints (("Goal"
           :in-theory (union-theories '(s03-reference-packet-command-effects acl2::s03-sampled-reference-clear-frame-p
                                        nth car-cons cdr-cons (:e zp) (:e binary-+) (:e eql) (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-a-matched-preterminal-sampler-header-exposes-the-released-reset-and-inactive-done
  (implies (s03-physical-packet-header-state-p pre partial wait length 0 1 0 0)
    (and (equal (s260-pin "rst_n" pre) 1) (equal (s260-pin "done" pre) 0)))
  :hints (("Goal"
           :in-theory (union-theories '(s03-physical-packet-header-state-p s03-measured-paths s260-pin
                                        car-cons cdr-cons (:e endp) (:e svar))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-the-packet-effect-projection-keeps-both-tape-counter-strobes
  (let ((commands (s03-measured-paths *s03-packet-output-paths* pre)))
    (and (equal (nth 1 (s03-packet-observable-effects commands)) (nth 1 commands))
         (equal (nth 2 (s03-packet-observable-effects commands)) (nth 2 commands))))
  :hints (("Goal"
           :in-theory (union-theories '(s03-packet-observable-effects s03-measured-paths take binary-append nth
                                        car-cons cdr-cons (:e equal) (:e endp) (:e svar) (:e zp) (:e binary-+))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(make-event
  (b* ((common '(s260-source-configuration))
       (pre `(mv-nth 1 (s03-configured-source-edge prior pin ,common)))
       (next `(mv-nth 0 (s03-configured-source-edge prior pin ,common)))
       (reference '(mv-nth 0 (acl2::ts-cycle pin edge rom sampled)))
       (partial '(acl2::tp-get :partial sampled))
       (tape '(acl2::tp-get :tape sampled))
       (rx '(acl2::tp-get :rx sampled))
       (parsed `(acl2::ts-parse (nth 6 ,rx) ,partial (acl2::tp-get :wait sampled)))
       (commands `(s03-measured-paths *s03-packet-output-paths* ,pre))
       (boundary
        `((equal (car pin) 1) (s03-service-command-state-matches-reference-p prior sampled)
          (s03-parser-inputs-defined-at-clock-p ,pre) (<= (len ,tape) 128)
          (s03-physical-packet-header-state-p ,pre ,partial physical-wait (len ,tape) 0 1 0 0)
          (implies (equal (cadr ,partial) 3) (equal physical-wait (acl2::tp-get :wait sampled)))
          (not (acl2::tp-get :plan sampled)) (not (acl2::tp-get :tx sampled))
          (acl2::tp-get :phase sampled)
          (implies (equal (acl2::tp-get :phase sampled) :cross)
            (< (nfix (acl2::tp-get :row sampled)) 511))
          (not (acl2::s03-sampled-reference-receives-clear-p sampled)))))
    `(progn
       (local (defthmd s03-a-related-preterminal-sampler-clock-disables-both-tape-counter-strobes
         (implies (and ,@boundary)
           (and (equal (nth 1 ,commands) 0) (equal (nth 2 ,commands) 0)))
         :hints (("Goal"
                  :use ((:instance s03-the-physical-packet-clock-matches-reference-actions-with-the-wait-invariant-only-for-settings
                                   (pins pin) (common ,common) (partial ,partial) (reference-wait (acl2::tp-get :wait sampled))
                                   (length (len ,tape)) (core-busy 0) (sampler-busy 1) (done 0) (winner 0))
                        (:instance s03-the-sampling-packet-reference-actions-disable-clear-and-append-when-clear-is-absent
                                   (packet (mv-nth 0 ,parsed)) (length (len ,tape)))
                        (:instance s03-the-packet-effect-projection-keeps-both-tape-counter-strobes (pre ,pre)))
                  :in-theory (union-theories '(s03-service-command-state-matches-reference-p
                                               acl2::s03-sampled-reference-receives-clear-p (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (defthmd stories260k-fit03-the-preterminal-sampler-counters-retain-the-reference-tape-and-cache-lengths
         (implies (and ,@boundary)
           (and (equal (nth 6 (s03-saved-parser-and-counters ,next)) (len (acl2::tp-get :tape ,reference)))
                (equal (nth 7 (s03-saved-parser-and-counters ,next)) (nfix (acl2::tp-get :cached ,reference)))))
         :hints (("Goal"
                  :use (s03-a-related-preterminal-sampler-clock-disables-both-tape-counter-strobes
                        (:instance s03-a-matched-preterminal-sampler-header-exposes-the-released-reset-and-inactive-done
                                   (pre ,pre) (partial ,partial) (wait physical-wait) (length (len ,tape)))
                        (:instance s03-the-sampler-tape-counter-inputs-come-from-the-related-saved-tape-counters
                                   (pins pin) (common ,common))
                        (:instance s03-the-next-saved-tape-counts-follow-the-physical-reset-clear-done-and-append-contacts
                                   (pins pin) (common ,common))
                        (:instance acl2::s03-the-released-preterminal-reference-sampler-preserves-the-command-fields-and-parser-result
                                   (acl2::pins pin) (acl2::edge edge) (acl2::rom rom) (acl2::s sampled) (acl2::field :tape))
                        (:instance acl2::s03-the-released-preterminal-reference-sampler-preserves-the-command-fields-and-parser-result
                                   (acl2::pins pin) (acl2::edge edge) (acl2::rom rom) (acl2::s sampled) (acl2::field :cached)))
                  :in-theory (union-theories '(s03-reference-tape-counter-clock cons-equal car-cons cdr-cons
                                               (:e member-equal) (:e equal) (:e <))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))))
