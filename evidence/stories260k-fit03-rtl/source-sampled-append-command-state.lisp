(in-package "SV")
(include-book "source-sampled-append-command"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-append-tape"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-append-idle-gates"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-append-saved-fields"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-idle-generator-state"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-receiver-cycle"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-command-seed-contacts"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthmd s03-the-command-and-work-clocks-read-the-same-counts-and-append-controls
  (b* ((env (s03-source-edge-environment prior pins common))
       ((mv next pre &) (s03-configured-source-edge prior pins common))
       ((mv work expanded &) (s03-work-edge env))
       (paths '("rst_n" "length" "cached" "done")))
    (and (equal work next)
         (equal (s03-measured-paths paths expanded) (s03-measured-paths paths pre))
         (equal (s03-measured-paths *s03-packet-output-paths* expanded)
                (s03-measured-paths *s03-packet-output-paths* pre))))
  :hints (("Goal"
           :use ((:instance s03-work-projection-preserves-the-source-state
                            (env (s03-source-edge-environment prior pins common)))
                 (:instance stories260k-fit03-work-observer-preserves-measured-contacts-on-both-clock-phases
                            (paths '("rst_n" "length" "cached" "done"))
                            (env (s03-source-edge-environment prior pins common)))
                 (:instance stories260k-fit03-work-observer-preserves-measured-contacts-on-both-clock-phases
                            (paths *s03-packet-output-paths*)
                            (env (s03-source-edge-environment prior pins common))))
           :in-theory (union-theories '(s03-configured-source-edge (:e s03-known-measured-paths-p))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-an-append-reply-vector-asserts-the-physical-response-and-write-contacts
  (implies (equal (s03-measured-paths *s03-packet-output-paths* pre) '(0 0 1 0 0 1 0 #x80))
    (and (equal (s260-pin "append_ok" pre) 1)
         (equal (s260-pin "respond" pre) 1)))
  :hints (("Goal"
           :in-theory (union-theories '(s03-measured-paths s260-pin cons-equal car-cons cdr-cons
                                        (:e equal) (:e endp) (:e svar))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-related-saved-command-counts-are-the-measured-pre-clock-counts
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
           :do-not '(preprocess)
           :do-not-induct t))))

(local (defthmd s03-scalar-clock-counts-and-reset-follow-the-four-contact-projection
  (implies (equal (s03-measured-paths '("rst_n" "length" "cached" "done") a)
                  (s03-measured-paths '("rst_n" "length" "cached" "done") b))
    (and (equal (s260-pin "rst_n" a) (s260-pin "rst_n" b))
         (equal (s260-pin "length" a) (s260-pin "length" b))
         (equal (s260-pin "cached" a) (s260-pin "cached" b))
         (equal (s260-pin "done" a) (s260-pin "done" b))))
  :hints (("Goal"
           :in-theory (union-theories '(s03-measured-paths s260-pin cons-equal (:e endp) (:e svar))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-length-of-one-more-token-is-the-next-counter
  (implies (true-listp tape)
    (equal (len (append tape (list token))) (1+ (len tape))))
  :hints (("Goal" :induct (len tape) :in-theory (enable len append)))))

(local (defthmd s03-an-appendable-tape-length-is-within-the-uncropped-counter-range
  (implies (< (len tape) 128)
    (and (<= (len tape) 128) (< (len tape) 255)))
  :hints (("Goal" :in-theory (enable len)))))

(local (defthmd s03-the-related-command-state-provides-append-receiver-tape-and-generator-invariants
  (implies (s03-service-command-state-matches-reference-p prior sampled)
    (and (s14-rxp (s03-receiver-state prior))
         (equal (s14-rx-decode (s03-receiver-state prior)) (acl2::tp-get :rx sampled))
         (s03-saved-tape-matches-logical-tape-p (acl2::tp-get :tape sampled) prior)
         (equal (s03-saved-seed-and-generator prior)
                (append (acl2::ts-initial (acl2::tp-get :seed sampled)) (acl2::tp-get :rng sampled)))))
  :hints (("Goal"
           :in-theory (union-theories '(s03-service-command-state-matches-reference-p)
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-append-saved-service-components-establish-the-command-relation
  (b* ((receiver (s03-receiver-state saved))
       (words (s03-saved-parser-and-counters saved))
       (tape (acl2::tp-get :tape reference)))
    (implies (and (s14-rxp receiver) (equal (s14-rx-decode receiver) (acl2::tp-get :rx reference))
                  (s03-saved-parser-matches-reference-p saved (acl2::tp-get :partial reference)
                                                      (nfix (acl2::tp-get :wait reference)))
                  (equal (nth 6 words) (len tape))
                  (equal (nth 7 words) (nfix (acl2::tp-get :cached reference)))
                  (s03-saved-tape-matches-logical-tape-p tape saved)
                  (equal (s03-saved-seed-and-generator saved)
                         (append (acl2::ts-initial (acl2::tp-get :seed reference))
                                 (acl2::tp-get :rng reference))))
      (s03-service-command-state-matches-reference-p saved reference)))
  :hints (("Goal"
           :in-theory (union-theories '(s03-service-command-state-matches-reference-p)
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-two-source-append-projections-have-their-three-clock-components
  (and (consp (s03-configured-source-edge prior pins common))
       (consp (cdr (s03-configured-source-edge prior pins common)))
       (consp (s03-work-edge (s03-source-edge-environment prior pins common)))
       (consp (cdr (s03-work-edge (s03-source-edge-environment prior pins common)))))
  :hints (("Goal"
           :in-theory (enable s03-configured-source-edge s03-source-edge s03-work-edge)))))

(defthmd s03-an-accepted-reference-append-establishes-the-next-saved-service-command-relation
  (b* ((common (s260-source-configuration))
       (env (s03-source-edge-environment prior pins common))
       ((mv next & &) (s03-work-edge env))
       ((mv & pre &) (s03-configured-source-edge prior pins common))
       ((mv reference & &) (acl2::ts-cycle pins edge rom sampled))
       (partial (acl2::tp-get :partial sampled))
       (tape (acl2::tp-get :tape sampled))
       (token (acl2::s03-sampled-reference-append-token sampled)))
    (implies (and (equal (car pins) 1) (bitp (cadr pins))
                  (s03-service-command-state-matches-reference-p prior sampled)
                  (s03-parser-inputs-defined-at-clock-p pre)
                  (s03-seed-word-tuple-defined-p (s03-saved-seed-and-generator prior))
                  (not (acl2::tp-get :tx sampled)) (not (acl2::tp-get :plan sampled)) (not (acl2::tp-get :phase sampled))
                  (true-listp tape) (< (len tape) 128) token
                  (s260-binding-agrees-p *s03-parked-issue-busy-bindings* env)
                  (s03-physical-packet-header-state-p pre partial physical-wait (len tape) 0 0 0 winner)
                  (implies (equal (cadr partial) 3)
                           (equal physical-wait (acl2::tp-get :wait sampled))))
      (and (s03-service-command-state-matches-reference-p next reference)
           (s03-saved-parser-fields-defined-p next))))
  :hints (("Goal"
           :use ((:instance s03-the-command-and-work-clocks-read-the-same-counts-and-append-controls
                            (common (s260-source-configuration)))
                 (:instance s03-the-related-saved-command-counts-are-the-measured-pre-clock-counts
                            (common (s260-source-configuration)))
                 (:instance s03-scalar-clock-counts-and-reset-follow-the-four-contact-projection
                            (a (mv-nth 1 (s03-trained-work-edge prior pins)))
                            (b (mv-nth 1 (s03-configured-source-edge prior pins (s260-source-configuration)))))
                 (:instance s03-a-released-reference-append-drives-the-physical-tape-token-and-success-reply
                            (common (s260-source-configuration)) (length (len (acl2::tp-get :tape sampled))))
                 (:instance s03-an-append-reply-vector-asserts-the-physical-response-and-write-contacts
                            (pre (mv-nth 1 (s03-trained-work-edge prior pins))))
                 (:instance s03-the-work-clock-measures-the-binary-reset-input (common (s260-source-configuration)))
                 (:instance s03-the-accepted-physical-append-clock-has-no-clear-seed-or-sampler-work
                            (env (s03-source-edge-environment prior pins (s260-source-configuration))))
                 (:instance s03-a-released-pin-preserves-source-and-reference-receiver-alignment-during-every-command
                            (common (s260-source-configuration)))
                 (:instance s03-the-typed-physical-append-clock-advances-length-and-empties-the-saved-parser
                            (common (s260-source-configuration)))
                 s03-the-related-command-state-provides-append-receiver-tape-and-generator-invariants
                 (:instance s03-the-parked-physical-append-keeps-the-logical-tape-prefix-and-appends-the-measured-token
                            (tape (acl2::tp-get :tape sampled)) (token (acl2::s03-sampled-reference-append-token sampled)))
                 (:instance s03-on-a-released-idle-source-clock-the-physical-generator-saved-words-do-not-change
                            (common (s260-source-configuration)))
                 (:instance s03-an-appendable-tape-length-is-within-the-uncropped-counter-range
                            (tape (acl2::tp-get :tape sampled)))
                 (:instance s03-the-length-of-one-more-token-is-the-next-counter
                            (tape (acl2::tp-get :tape sampled)) (token (acl2::s03-sampled-reference-append-token sampled)))
                 (:instance acl2::s03-a-legal-reference-append-changes-the-tape-and-reply-without-changing-the-cache-or-generator
                            (acl2::sampled sampled) (acl2::pins pins) (acl2::edge edge) (acl2::rom rom))
                 (:instance s03-the-two-source-append-projections-have-their-three-clock-components
                            (common (s260-source-configuration)))
                 (:instance s03-the-append-saved-service-components-establish-the-command-relation
                            (saved (mv-nth 0 (s03-work-edge
                                              (s03-source-edge-environment prior pins (s260-source-configuration)))))
                            (reference (mv-nth 0 (acl2::ts-cycle pins edge rom sampled)))))
           :in-theory (union-theories '(s03-trained-work-edge (:e equal) (:e bitp) (:e nth) (:e nfix)
                                        (:e zp) (:e binary-+) (:e <) cons-equal car-cons cdr-cons)
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
