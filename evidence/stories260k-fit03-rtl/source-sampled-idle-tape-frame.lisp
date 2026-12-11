(in-package "SV")
(include-book "source-sampled-reusable-parked-decoder"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-saved-counters"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-related-length"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-tape-write-frame"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthmd s03-the-idle-tape-write-enable-is-the-physical-cea-contact
  (equal (svex-env-lookup "we" (s03-measured-tape-primitive-inputs pre))
         (s260-pin '("tape_ram" . "CEA") pre))
  :hints (("Goal"
           :in-theory (e/d (s03-measured-tape-primitive-inputs s03-measured-paths s260-pin
                            pairlis$ svex-env-lookup-of-cons-split)
                           (svex-env-lookup))
           :do-not-induct t))))

(local (defthmd s03-a-physical-tape-of-length-at-most-129-has-only-eleven-bit-addresses
  (implies (and (natp probe) (< probe (len tape)) (<= (len tape) 129))
    (unsigned-byte-p 11 probe))
  :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p) :do-not-induct t))))

(local (defthmd s03-the-tape-counter-selection-reads-its-two-physical-packet-strobes
  (let ((outputs (s03-measured-paths *s03-packet-output-paths* pre)))
    (and (equal (nth 1 outputs) (s260-pin "clear" pre))
         (equal (nth 2 outputs) (s260-pin "append_ok" pre))))
  :hints (("Goal"
           :in-theory (union-theories '(s03-measured-paths s260-pin nth car-cons cdr-cons
                                        (:e zp) (:e binary-+) (:e endp) (:e svar))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-a-reusable-idle-tape-length-is-below-the-counter-saturation-point
  (implies (acl2::s03-sampled-tape-capacity-p reference)
    (and (<= (len (acl2::tp-get :tape reference)) 129)
         (< (len (acl2::tp-get :tape reference)) 255)))
  :hints (("Goal" :in-theory (e/d (acl2::s03-sampled-tape-capacity-p) (acl2::tp-get))))))

(make-event
  (b* ((common '(s260-source-configuration))
       (env `(s03-source-edge-environment prior pins ,common))
       (pre '(mv-nth 1 (s03-trained-work-edge prior pins)))
       (conf `(s03-configured-source-edge prior pins ,common))
       (cp `(mv-nth 1 ,conf)) (next `(mv-nth 0 ,conf))
       (view '(s03-observe-sampled-source-edge prior pins edge ghost))
       (source `(mv-nth 0 ,view))
       (tape '(acl2::tp-get :tape reference))
       (cached '(nfix (acl2::tp-get :cached reference)))
       (probe `(s03-saved-tape-matches-logical-tape-p-witness ,tape ,next))
       (base `((s03-reusable-sampled-parked-state-p prior ghost reference cursor rom)
               (equal (car pins) 1) (bitp (cadr pins)) (not (acl2::tp-get :tx reference))
               (equal (s260-pin "append_ok" ,pre) 0) (equal (s260-pin "clear" ,pre) 0))))
    `(progn
       (local (defthmd s03-an-idle-clock-without-an-append-or-clear-retains-the-physical-tape
         (implies (and ,@base)
           (s03-saved-tape-matches-logical-tape-p ,tape ,next))
         :hints (("Goal"
                  :use (stories260k-fit03-the-related-parked-clock-derives-the-physical-parser-and-all-decoded-command-strobes
                        s03-a-reusable-idle-tape-length-is-below-the-counter-saturation-point
                        (:instance s03-a-parked-clock-without-an-append-or-completion-has-no-score-or-tape-write (env ,env))
                        (:instance s03-the-idle-tape-write-enable-is-the-physical-cea-contact (pre ,pre))
                        (:instance s03-a-physical-tape-of-length-at-most-129-has-only-eleven-bit-addresses (tape ,tape) (probe ,probe))
                        (:instance s03-saved-tape-matches-logical-tape-p-necc (tape ,tape) (saved prior) (probe ,probe))
                        (:instance stories260k-fit03-a-configured-edge-with-the-write-port-low-frames-the-physical-tape-regardless-of-read-controls
                                   (probe ,probe)))
                  :expand ((s03-saved-tape-matches-logical-tape-p ,tape ,next))
                  :in-theory (union-theories '(s03-reusable-sampled-parked-state-p s03-sampled-parked-command-state-p
                                               s03-service-command-state-matches-reference-p s03-trained-work-edge
                                               s03-measured-paths s260-pin cons-equal car-cons cdr-cons
                                               (:e bitp) (:e endp) (:e svar) (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (defthmd s03-a-related-released-idle-clock-without-an-append-or-clear-keeps-both-tape-counters-and-the-entire-physical-tape
         (implies (and ,@base)
           (and (equal (nth 6 (s03-saved-parser-and-counters ,source)) (len ,tape))
                (equal (nth 7 (s03-saved-parser-and-counters ,source)) ,cached)
                (s03-saved-tape-matches-logical-tape-p ,tape ,source)))
         :hints (("Goal"
                  :use (s03-an-idle-clock-without-an-append-or-clear-retains-the-physical-tape
                        stories260k-fit03-the-related-parked-clock-derives-the-physical-parser-and-all-decoded-command-strobes
                        stories260k-fit03-the-actual-tape-and-cache-length-contacts-read-the-related-reference-counts
                        s03-each-sampled-source-observer-record-contains-the-measured-post-edge-tx
                        s03-a-reusable-idle-tape-length-is-below-the-counter-saturation-point
                        (:instance s03-the-tape-counter-selection-reads-its-two-physical-packet-strobes (pre ,cp))
                        (:instance s03-the-next-saved-tape-counts-follow-the-physical-reset-clear-done-and-append-contacts
                                   (common ,common))
                        (:instance s03-physical-work-and-configured-clocks-have-the-same-saved-successor (common ,common))
                        (:instance stories260k-fit03-work-observer-preserves-measured-contacts-on-both-clock-phases
                                   (paths '("rst_n" "done" "length" "cached" "clear" "append_ok")) (env ,env)))
                  :in-theory (union-theories '(s03-reusable-sampled-parked-state-p s03-sampled-parked-command-state-p
                                               s03-trained-work-edge s03-configured-source-edge s03-reference-tape-counter-clock
                                               s03-measured-paths s260-pin cons-equal car-cons cdr-cons
                                               (:e s03-known-measured-paths-p) (:e bitp) (:e endp) (:e svar) (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))))
