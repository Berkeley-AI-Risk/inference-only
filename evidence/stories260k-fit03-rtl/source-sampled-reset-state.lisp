(in-package "SV")
(include-book "source-sampled-observed-reset-record"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-parser-pin-transition"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-seed-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-seed-initialization"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-tape-prefix-refinement"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defund s03-service-command-state-matches-reference-p (saved reference)
  (b* ((receiver (s03-receiver-state saved))
       (parser (s03-saved-parser-and-counters saved))
       (tape (acl2::tp-get :tape reference)))
    (and (s14-rxp receiver) (equal (s14-rx-decode receiver) (acl2::tp-get :rx reference))
         (s03-saved-parser-matches-reference-p saved (acl2::tp-get :partial reference)
                                             (nfix (acl2::tp-get :wait reference)))
         (equal (nth 6 parser) (len tape))
         (equal (nth 7 parser) (nfix (acl2::tp-get :cached reference)))
         (s03-saved-tape-matches-logical-tape-p tape saved)
         (equal (s03-saved-seed-and-generator saved)
                (append (acl2::ts-initial (acl2::tp-get :seed reference)) (acl2::tp-get :rng reference))))))

(local (defthmd s03-receiver-after-the-reset-edge-has-its-full-defined-reset-state
  (equal (s03-receiver-state (mv-nth 0 (s03-configured-source-edge prior (list 0 rx) common)))
         '(0 0 0 0 1 1 0 0))
  :hints (("Goal"
           :use ((:instance s03-source-receiver-reads-the-updated-delay-state
                            (env (s03-source-edge-environment prior (list 0 rx) common)))
                 (:instance s03-high-equations-denote-the-post-edge-source-probes
                            (paths *s03-rx-contact-paths*)
                            (env (s03-source-edge-environment prior (list 0 rx) common)))
                 (:instance s03-source-rx-resets-to-the-reference-initial-receiver
                            (env (cdr (s03-source-edge-environment prior (list 0 rx) common)))))
           :in-theory (union-theories '(s03-configured-source-edge s03-source-edge-environment acons car-cons
                                        cdr-cons (:e s03-known-measured-paths-p))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-first-observed-reset-enable-and-single-reset-probe-read-the-same-pin
  (equal (car (s03-measured-paths *s03-observed-reset-pre-paths* pre))
         (car (s03-measured-paths '("rst_n") pre)))
  :hints (("Goal"
           :expand ((s03-measured-paths *s03-observed-reset-pre-paths* pre)
                    (s03-measured-paths '("rst_n") pre))
           :in-theory (union-theories '(car-cons (:e car) (:e endp) (:e cdr) (:e svar))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-first-observed-seed-clock-input-and-single-reset-probe-read-the-same-pin
  (equal (car (s03-measured-paths *s03-seed-contact-input-paths* pre))
         (car (s03-measured-paths '("rst_n") pre)))
  :hints (("Goal"
           :expand ((s03-measured-paths *s03-seed-contact-input-paths* pre)
                    (s03-measured-paths '("rst_n") pre))
           :in-theory (union-theories '(car-cons (:e car) (:e endp) (:e cdr) (:e svar))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-a-source-reset-gives-the-measured-generator-its-reset-control
  (implies (equal (car pins) 0)
    (equal (car (s03-measured-paths *s03-seed-contact-input-paths*
                 (mv-nth 1 (s03-source-edge (s03-source-edge-environment prior pins common)))))
           0))
  :hints (("Goal"
           :use (stories260k-fit03-an-asserted-source-reset-suppresses-all-observed-work-enables-and-drives-idle-tx
                 (:instance stories260k-fit03-work-observer-preserves-measured-contacts-on-both-clock-phases
                            (paths '("rst_n")) (env (s03-source-edge-environment prior pins common)))
                 (:instance s03-first-observed-reset-enable-and-single-reset-probe-read-the-same-pin
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                 (:instance s03-first-observed-seed-clock-input-and-single-reset-probe-read-the-same-pin
                            (pre (mv-nth 1 (s03-source-edge (s03-source-edge-environment prior pins common))))))
           :in-theory (union-theories '(car-cons (:e s03-known-measured-paths-p) (:e len) (:e repeat) (:e car))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(local (defthmd s03-the-four-saved-generator-words-are-checked-sampler-delays
  (s03-contact-saved-state-check-p *s03-sampler-seed-paths*)
  :hints (("Goal"
           :in-theory (union-theories '((:e s03-contact-saved-state-check-p)) (theory 'minimal-theory))))))

(local (defthmd s03-the-saved-generator-is-initialized-on-the-actual-reset-edge
  (b* ((env (s03-source-edge-environment prior pins common))
       (next (mv-nth 0 (s03-work-edge env))))
    (implies (equal (car pins) 0)
      (equal (s03-saved-seed-and-generator next) '(1 0 1 0))))
  :hints (("Goal"
           :use (s03-a-source-reset-gives-the-measured-generator-its-reset-control
                 s03-the-four-saved-generator-words-are-checked-sampler-delays
                 (:instance stories260k-fit03-asserted-source-reset-initializes-the-generator-from-arbitrary-prior-words
                            (env (s03-source-edge-environment prior pins common)))
                 (:instance stories260k-fit03-work-observer-preserves-measured-contacts-on-both-clock-phases
                            (paths *s03-sampler-seed-paths*) (env (s03-source-edge-environment prior pins common)))
                 (:instance s03-a-checked-contact-projection-reads-prior-and-next-saved-state
                            (paths *s03-sampler-seed-paths*)))
           :in-theory (union-theories '(s03-saved-seed-and-generator (:e s03-known-measured-paths-p))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defthm stories260k-fit03-reset-establishes-the-saved-uart-parser-tape-and-generator-relation
  (let ((next (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior (list 0 rx) common)))))
    (s03-service-command-state-matches-reference-p next (acl2::ts-reset)))
  :hints (("Goal"
           :use (s03-receiver-after-the-reset-edge-has-its-full-defined-reset-state
                 stories260k-fit03-a-sampled-reset-initializes-the-saved-packet-prefix-and-tape-counters
                 stories260k-fit03-a-sampled-reset-establishes-the-saved-parser-reference-relation
                 (:instance s03-the-saved-generator-is-initialized-on-the-actual-reset-edge (pins (list 0 rx)))
                 (:instance s03-work-projection-preserves-the-source-state
                            (env (s03-source-edge-environment prior (list 0 rx) common)))
                 (:instance stories260k-fit03-an-empty-reference-tape-matches-any-physical-ram-initialization
                            (prior (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior (list 0 rx) common))))))
           :in-theory (union-theories '(s03-service-command-state-matches-reference-p s03-configured-source-edge
                                        (:e acl2::ts-reset) (:e acl2::tp-get) (:e acl2::ts-initial)
                                        (:e s14-rxp) (:e s14-rx-decode) (:e len) (:e nth)
                                        car-cons (:e car) (:e equal) (:e nfix) (:e append))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))
  :rule-classes nil)
