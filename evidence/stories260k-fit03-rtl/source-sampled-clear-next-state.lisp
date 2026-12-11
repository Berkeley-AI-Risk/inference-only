(in-package "SV")
(include-book "source-sampled-clear-control-state"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-clear-generator"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-reset-state"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-receiver-cycle"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reference-sampled-clear-cycle"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (defthmd s03-the-new-reference-field-is-visible-without-changing-other-fields
  (equal (acl2::tp-get key (acl2::tp-set field value sampled))
         (if (equal key field) value (acl2::tp-get key sampled)))
  :hints (("Goal" :induct (put-assoc-equal field value sampled)
           :in-theory (enable acl2::tp-get acl2::tp-set put-assoc-equal)))))

(local (defthmd s03-the-reference-clear-command-empties-the-session-and-restores-the-configured-generator
  (let ((next (mv-nth 0 (acl2::ts-cycle pins edge rom sampled)))
        (seed (acl2::tp-get :seed sampled)))
    (implies (and (equal (car pins) 1) (not (acl2::tp-get :tx sampled))
                  (acl2::s03-sampled-reference-receives-clear-p sampled))
      (and (equal (acl2::tp-get :partial next) nil)
           (equal (acl2::tp-get :wait next) nil)
           (equal (acl2::tp-get :tape next) nil)
           (equal (acl2::tp-get :cached next) nil)
           (equal (acl2::tp-get :seed next) seed)
           (equal (acl2::tp-get :rng next) (acl2::ts-initial seed)))))
  :hints (("Goal"
           :use ((:instance acl2::s03-a-released-clear-preempts-the-reference-core-and-sampler-and-rewinds-the-generator
                            (acl2::pins pins) (acl2::edge edge) (acl2::rom rom) (acl2::sampled sampled)))
           :in-theory (union-theories '(s03-the-new-reference-field-is-visible-without-changing-other-fields
                                        acl2::tp-reply acl2::ts-update mv-nth car-cons cdr-cons
                                        (:e acl2::tp-get) (:e equal) (:e endp) (:e zp))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(local (defthmd s03-the-measured-rewind-command-has-the-actual-clear-pin-high
  (implies (equal (s03-measured-paths *s03-seed-contact-input-paths* pre)
                  (list 1 1 settings payload phase row seed-lo seed-hi lo hi))
    (equal (s260-pin "clear" pre) 1))
  :hints (("Goal"
           :in-theory (e/d (s03-measured-paths s260-pin cons-equal car-cons cdr-cons)
                           (svex-env-lookup))))))

(local (defthmd s03-two-copies-of-the-configured-pair-are-the-four-saved-rewind-words
  (implies (equal initial (list seed-lo seed-hi))
    (equal (append initial initial) (list seed-lo seed-hi seed-lo seed-hi)))
  :hints (("Goal"
           :in-theory (union-theories '(binary-append car-cons cdr-cons (:e endp))
                                      (theory 'minimal-theory))))))

(defthm stories260k-fit03-released-source-clear-enters-the-matching-empty-session-while-the-receiver-continues
  (b* (((mv next pre &) (s03-work-edge (s03-source-edge-environment prior pins common)))
       ((mv ref-next & &) (acl2::ts-cycle pins edge rom sampled))
       (receiver (s03-receiver-state prior))
       (initial (acl2::ts-initial (acl2::tp-get :seed sampled))))
    (implies (and (equal (car pins) 1) (bitp (cadr pins))
                  (not (acl2::tp-get :tx sampled))
                  (acl2::s03-sampled-reference-receives-clear-p sampled)
                  (s14-rxp receiver) (equal (s14-rx-decode receiver) (acl2::tp-get :rx sampled))
                  (unsigned-byte-p 64 seed-lo) (unsigned-byte-p 64 seed-hi)
                  (equal (list seed-lo seed-hi) initial)
                  (equal (s03-measured-paths *s03-seed-contact-input-paths* pre)
                         (list 1 1 settings payload phase row seed-lo seed-hi lo hi)))
      (and (s03-service-command-state-matches-reference-p next ref-next)
           (equal (s03-pre-head-saved-cursor next) *s03-sampled-reset-core-cursor*)
           (equal (car (s03-service-sampler-state next)) 0)
           (equal (s03-iterative-engine-saved :divider next) '(0 0 0 0 0 0 0 0 0 0 0))
           (equal (s03-iterative-engine-saved :root next) '(0 0 0 0 0 0 0 0)))))
  :hints (("Goal"
           :use (s03-the-reference-clear-command-empties-the-session-and-restores-the-configured-generator
                 stories260k-fit03-a-released-clear-empties-the-saved-command-state-and-parks-the-working-units
                 s03-a-released-pin-preserves-source-and-reference-receiver-alignment-during-every-command
                 s03-the-released-source-clear-restores-the-configured-generator-in-the-record-and-saved-state
                 (:instance s03-two-copies-of-the-configured-pair-are-the-four-saved-rewind-words
                            (initial (acl2::ts-initial (acl2::tp-get :seed sampled))))
                 (:instance s03-the-measured-rewind-command-has-the-actual-clear-pin-high
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                 (:instance stories260k-fit03-an-empty-reference-tape-matches-any-physical-ram-initialization
                            (prior (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior pins common))))))
           :in-theory (union-theories '(s03-service-command-state-matches-reference-p
                                        car-cons cdr-cons (:e len) (:e nfix) (:e equal) (:e append) (:e repeat))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))
  :rule-classes nil)
