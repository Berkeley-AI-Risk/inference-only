(in-package "SV")
(include-book "source-sampled-append-command"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-append-idle-gates"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-append-tape"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-idle-record-effects"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-packet-transmit-cycle"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-command-seed-contacts"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthmd s03-the-append-output-vector-asserts-the-measured-write-and-reply-pins
  (implies (equal (s03-measured-paths *s03-packet-output-paths* pre) '(0 0 1 0 0 1 0 #x80))
    (and (equal (s260-pin "append_ok" pre) 1)
         (equal (s03-packet-observable-effects (s03-measured-paths *s03-packet-output-paths* pre))
                '(0 0 1 0 0 1 0 #x80))))
  :hints (("Goal"
           :in-theory (union-theories '(s03-measured-paths s260-pin cons-equal car-cons cdr-cons
                                        (:e s03-packet-observable-effects) (:e equal) (:e endp) (:e svar))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-physical-append-length-is-the-length-of-the-related-tape
  (b* (((mv & pre &) (s03-trained-work-edge prior pins)))
    (implies (s03-service-command-state-matches-reference-p prior sampled)
      (equal (s260-pin "length" pre) (len (acl2::tp-get :tape sampled)))))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-parser-prefix-and-tape-counters-project-the-actual-prior-and-next-saved-state
                            (common (s260-source-configuration)))
                 (:instance stories260k-fit03-work-observer-preserves-measured-contacts-on-both-clock-phases
                            (paths *s03-parser-and-counter-paths*)
                            (env (s03-source-edge-environment prior pins (s260-source-configuration)))))
           :in-theory (union-theories '(s03-trained-work-edge s03-service-command-state-matches-reference-p
                                        s03-measured-paths s260-pin nth car-cons cdr-cons
                                        (:e s03-known-measured-paths-p) (:e zp) (:e binary-+) (:e endp) (:e svar))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(local (defthmd s03-an-appendable-tape-length-fits-the-physical-counter
  (implies (< (len tape) 128) (unsigned-byte-p 8 (len tape)))
  :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p)))))

(local (defthmd s03-a-released-append-without-a-seed-write-has-no-command-marker
  (implies (and (equal (s260-pin "rst_n" pre) 1) (equal (s260-pin "clear" pre) 0)
                (equal (s260-pin "seed_write" pre) 0))
    (equal (s03-observed-sampler-command-effects pre post edge) nil))
  :hints (("Goal"
           :in-theory (union-theories '(s03-observed-sampler-command-effects binary-append
                                        (:e endp) (:e equal))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-v2-matcher-accepts-one-identical-ordered-write
  (let ((effect (list (list :write edge (list :tape length) token))))
    (acl2::tp-v2-effects-okp effect effect))
  :hints (("Goal"
           :in-theory (union-theories '(acl2::tp-v2-effects-okp acl2::tp-v2-read-batch-p
                                        mv-nth car-cons cdr-cons endp (:e equal) (:e binary-+) (:e zp))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-append-reply-bit-decodes-as-the-same-binary-value
  (equal (s260-pin-word (acl2::tp-tx-pin tx) 1 nil) (acl2::tp-tx-pin tx))
  :hints (("Goal"
           :in-theory (union-theories '(acl2::tp-tx-pin (:e s260-pin-word))
                                      (theory 'minimal-theory))))))

(defthm stories260k-fit03-the-decoded-physical-append-matches-the-reference-tape-write-and-uart-reply
  (b* ((common (s260-source-configuration))
       (env (s03-source-edge-environment prior pins common))
       ((mv & pre &) (s03-work-edge env))
       ((mv & configured &) (s03-configured-source-edge prior pins common))
       ((mv next record &) (s03-observe-sampled-source-edge prior pins edge ghost))
       ((mv reference effects commit) (acl2::ts-cycle pins edge rom sampled))
       (partial (acl2::tp-get :partial sampled))
       (tape (acl2::tp-get :tape sampled))
       (token (acl2::s03-sampled-reference-append-token sampled))
       (after (s14-uart-ghost-next (s03-saved-transmitter prior) cursor
                                  (s03-reference-transmit-word (s03-transmit-command pre)))))
    (implies (and (equal (car pins) 1) (bitp (cadr pins))
                  (s03-service-command-state-matches-reference-p prior sampled)
                  (s03-saved-transmit-state-matches-reference-p prior cursor nil)
                  (not (acl2::tp-get :tx sampled)) (not (acl2::tp-get :plan sampled)) (not (acl2::tp-get :phase sampled))
                  (true-listp tape) (< (len tape) 128) token
                  (s260-binding-agrees-p *s03-parked-issue-busy-bindings* env)
                  (s03-physical-packet-header-state-p configured partial physical-wait (len tape) 0 0 0 winner)
                  (implies (equal (cadr partial) 3)
                           (equal physical-wait (acl2::tp-get :wait sampled))))
      (and (s03-sampled-clock-record-agrees-p rom record reference effects commit)
           (s03-saved-transmit-state-matches-reference-p next after (acl2::tp-get :tx reference))
           (s03-saved-tape-matches-logical-tape-p (acl2::tp-get :tape reference) next))))
  :hints (("Goal"
           :use ((:instance s03-a-released-reference-append-drives-the-physical-tape-token-and-success-reply
                            (common (s260-source-configuration)) (length (len (acl2::tp-get :tape sampled))))
                 (:instance s03-the-append-output-vector-asserts-the-measured-write-and-reply-pins
                            (pre (mv-nth 1 (s03-trained-work-edge prior pins))))
                 s03-the-physical-append-length-is-the-length-of-the-related-tape
                 (:instance s03-an-appendable-tape-length-fits-the-physical-counter (tape (acl2::tp-get :tape sampled)))
                 (:instance s03-the-work-clock-measures-the-binary-reset-input (common (s260-source-configuration)))
                 (:instance s03-the-accepted-physical-append-clock-has-no-clear-seed-or-sampler-work
                            (env (s03-source-edge-environment prior pins (s260-source-configuration))))
                 (:instance s03-the-physical-append-observer-emits-one-tape-row-at-the-current-length
                            (env (s03-source-edge-environment prior pins (s260-source-configuration)))
                            (length (len (acl2::tp-get :tape sampled))) (token (acl2::s03-sampled-reference-append-token sampled)))
                 s03-the-parked-idle-source-clock-record-contains-only-command-and-tape-write-effects
                 (:instance s03-a-released-append-without-a-seed-write-has-no-command-marker
                            (pre (mv-nth 1 (s03-trained-work-edge prior pins))) (post (mv-nth 2 (s03-trained-work-edge prior pins))))
                 (:instance s03-the-parked-physical-append-keeps-the-logical-tape-prefix-and-appends-the-measured-token
                            (tape (acl2::tp-get :tape sampled)) (token (acl2::s03-sampled-reference-append-token sampled)))
                 (:instance s03-the-released-packet-reply-drives-the-reference-next-bit-and-transmitter-state
                            (common (s260-source-configuration)))
                 (:instance acl2::s03-the-released-idle-reference-append-writes-exactly-one-token-and-starts-the-acknowledgment
                            (acl2::sampled sampled) (acl2::pins pins) (acl2::edge edge) (acl2::rom rom))
                 (:instance acl2::s03-a-legal-reference-append-changes-the-tape-and-reply-without-changing-the-cache-or-generator
                            (acl2::sampled sampled) (acl2::pins pins) (acl2::edge edge) (acl2::rom rom))
                 (:instance s03-the-v2-matcher-accepts-one-identical-ordered-write
                            (length (len (acl2::tp-get :tape sampled))) (token (acl2::s03-sampled-reference-append-token sampled)))
                 s03-each-sampled-source-observer-record-contains-the-measured-post-edge-tx)
           :in-theory (union-theories '(s03-trained-work-edge s03-service-command-state-matches-reference-p
                                        s03-sampled-clock-record-agrees-p s03-the-append-reply-bit-decodes-as-the-same-binary-value
                                        s260-effect-rows binary-append mv-nth car-cons cdr-cons
                                        (:e equal) (:e zp) (:e bitp) (:e unsigned-byte-p) (:e endp) (:e nth))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))
  :rule-classes nil)
