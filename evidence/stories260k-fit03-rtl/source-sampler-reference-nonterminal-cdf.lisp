(in-package "SV")
(include-book "source-sampler-reference-terminal-clock"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthm s03-an-event-list-with-one-head-and-no-tail-is-that-singleton
  (implies (and (equal (car events) head) (equal (cdr events) nil) (consp head))
    (equal events (list head)))
  :hints (("Goal" :cases ((consp events))))
  :rule-classes nil))

(local (defthmd s03-defined-nonterminal-cdf-contacts-emit-one-crossing-and-no-commit
  (b* (((mv & pre post) (s03-work-edge env))
       (row (acl2::tp-get :row sampled))
       (prefix (acl2::tp-get :prefix sampled))
       (mass (acl2::tp-get :row-data sampled))
       (target (acl2::tp-get :target sampled))
       (owner (acl2::tp-get :owner sampled))
       (crossing (list :cdf-cross owner row prefix mass target (+ prefix mass)
                       (acl2::ts-cdf-cross-p prefix mass target))))
    (implies (and (s03-cdf-physical-fields-match-reference-p pre sampled)
                  (not (equal row 511))
                  (equal (s260-pin "rst_n" pre) 1) (equal (s260-pin "clear" pre) 0)
                  (equal (s260-pin "score_write" pre) 0)
                  (equal (s260-pin '("sampler" . "phase") pre) 9))
      (and (equal (s260-pin "done" pre) 0)
           (equal (s03-observed-sampler-phase-effects pre post owner) (list crossing)))))
  :hints (("Goal"
           :use (s03-live-cdf-clock-reports-done-only-on-row-511-and-selects-the-interval-token
                 (:instance s03-the-live-source-cdf-crossing-record-reports-the-exact-physical-interval
                            (owner (acl2::tp-get :owner sampled)))
                 (:instance s03-cdf-evaluation-inputs-are-the-actual-control-and-sampler-contacts
                            (pre (mv-nth 1 (s03-work-edge env))))
                 (:instance s03-known-unsigned-sampler-words-decode-without-changing-their-value
                            (width 4) (raw 9))
                 (:instance s03-cdf-phase-effects-after-the-crossing-record-the-terminal-sampled-token-and-generator
                            (pre (mv-nth 1 (s03-work-edge env))) (post (mv-nth 2 (s03-work-edge env)))
                            (owner (acl2::tp-get :owner sampled)))
                 (:instance s03-an-event-list-with-one-head-and-no-tail-is-that-singleton
                            (events (s03-observed-sampler-phase-effects (mv-nth 1 (s03-work-edge env))
                                      (mv-nth 2 (s03-work-edge env)) (acl2::tp-get :owner sampled)))
                            (head (list :cdf-cross (acl2::tp-get :owner sampled)
                                        (acl2::tp-get :row sampled) (acl2::tp-get :prefix sampled)
                                        (acl2::tp-get :row-data sampled) (acl2::tp-get :target sampled)
                                        (+ (acl2::tp-get :prefix sampled) (acl2::tp-get :row-data sampled))
                                        (acl2::ts-cdf-cross-p (acl2::tp-get :prefix sampled)
                                                             (acl2::tp-get :row-data sampled)
                                                             (acl2::tp-get :target sampled))))))
           :in-theory (union-theories '(s03-cdf-physical-fields-match-reference-p
                                        s03-sampler-effect-word bitp (:e posp) (:e unsigned-byte-p)
                                        (:e equal) (:e consp))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(defthmd s03-the-live-nonterminal-cdf-clock-matches-the-reference-crossing-without-commit
  (b* (((mv & pre post) (s03-work-edge env))
       (row (acl2::tp-get :row sampled))
       (owner (acl2::tp-get :owner sampled)))
    (implies (and (s03-cdf-physical-fields-match-reference-p pre sampled)
                  (not (equal row 511))
                  (equal (s260-pin "rst_n" pre) 1) (equal (s260-pin "clear" pre) 0)
                  (equal (s260-pin "score_write" pre) 0)
                  (equal (s260-pin '("sampler" . "phase") pre) 9))
      (and (equal (s260-pin "done" pre) 0)
           (equal (s03-observed-sampler-phase-effects pre post owner)
                  (mv-nth 1 (acl2::ts-sample-clock rom sampled)))
           (equal (mv-nth 2 (acl2::ts-sample-clock rom sampled)) nil))))
  :hints (("Goal"
           :use (s03-defined-nonterminal-cdf-contacts-emit-one-crossing-and-no-commit
                 (:instance acl2::s03-reference-cdf-clock-before-the-last-row-emits-only-the-crossing
                            (acl2::sampled sampled) (acl2::rom rom)))
           :in-theory (union-theories '(s03-cdf-physical-fields-match-reference-p
                                        unsigned-byte-p integer-range-p natp mv-nth
                                        car-cons cdr-cons (:e expt) (:e equal) (:e zp) (:e binary-+))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
