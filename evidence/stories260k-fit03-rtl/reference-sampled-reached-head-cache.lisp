(in-package "ACL2")
(include-book "reference-sampled-logit-clear-canonical"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "reference-sampled-head-completed-ram"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthmd s03-head-cache-agreement-is-symmetric
  (implies (m5d-agree dirty a b) (m5d-agree dirty b a))
  :hints (("Goal" :expand ((m5d-agree dirty b a))
           :use ((:instance m5d-agree-necc (key (m5d-agree-witness dirty b a))))
           :in-theory (theory 'minimal-theory)))))

(local (defthmd s03-head-cache-agreement-is-transitive
  (implies (and (m5d-agree dirty a b) (m5d-agree dirty b c))
    (m5d-agree dirty a c))
  :hints (("Goal" :expand ((m5d-agree dirty a c))
           :use ((:instance m5d-agree-necc (key (m5d-agree-witness dirty a c)))
                 (:instance m5d-agree-necc (a b) (b c) (key (m5d-agree-witness dirty a c))))
           :in-theory (theory 'minimal-theory)))))

(local (defthmd s03-the-normalized-head-suffix-is-the-four-logit-and-selection-blocks
  (equal (m5d-remaining-plan 98 0 pos pos) (nthcdr 4 (tp-head pos)))
  :hints (("Goal"
           :in-theory (e/d (m5d-remaining-plan m5d-local-blocks m5d-region-blocks
                            m5d-source-region m5d-after-region)
                           (tp-head tp-layer m5d-prefix-blocks nthcdr))
           :do-not-induct t))))

(local (defund s03-cache-frame-logit-plan (pos)
  (list (s03-reference-head-clear-block pos) (s03-reference-head-logit-block pos))))

(local (defthmd s03-both-logit-and-reduction-plans-have-position-independent-cache-footprints
  (and (m5d-canonicalizable (nthcdr 4 (tp-head pos)))
       (equal (m5d-canonical-plan (nthcdr 4 (tp-head pos))) (nthcdr 4 (tp-head 0)))
       (m5d-canonicalizable (s03-cache-frame-logit-plan pos))
       (equal (m5d-canonical-plan (s03-cache-frame-logit-plan pos)) (s03-cache-frame-logit-plan 0)))
  :hints (("Goal"
           :in-theory (enable tp-head tp-rms tp-block nthcdr s03-cache-frame-logit-plan
                              s03-reference-head-clear-block s03-reference-head-logit-block)
           :do-not-induct t))))

(local (defthmd s03-all-post-normalization-stores-are-within-the-head-scratch-set
  (and (m5d-plan-only-writes (m5d-remaining-plan 98 0 pos pos) *m5d-head-writes*)
       (m5d-plan-only-writes (s03-cache-frame-logit-plan pos) *m5d-head-writes*))
  :hints (("Goal"
           :use (s03-the-normalized-head-suffix-is-the-four-logit-and-selection-blocks
                 s03-both-logit-and-reduction-plans-have-position-independent-cache-footprints
                 (:instance m5d-canonical-writes (plan (nthcdr 4 (tp-head pos))) (dirty *m5d-head-writes*))
                 (:instance m5d-canonical-writes (plan (s03-cache-frame-logit-plan pos)) (dirty *m5d-head-writes*)))
           :in-theory (union-theories '((:e m5d-plan-only-writes) (:e tp-head) (:e nthcdr)
                                        (:e s03-cache-frame-logit-plan) (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-the-known-length-of-the-tape-selects-its-final-position
  (implies (and (natp pos) (equal (len tape) (1+ pos)))
    (equal (1- (len tape)) pos))
  :hints (("Goal" :in-theory (enable natp) :do-not-induct t))))

(local (defthmd s03-the-canonical-fresh-normalization-is-the-completed-pc98-block-prefix
  (implies (and (natp pos) (equal (len tape) (1+ pos)))
    (equal (tp-run-plan (m5d-prior-clock-blocks 98 0 pos) nil rom tape)
           (tp-run-plan (tp-rms :final :x 64 0 pos)
                        (s03-fresh-model-before-final-normalization rom tape) rom tape)))
  :hints (("Goal"
           :use (s03-the-known-length-of-the-tape-selects-its-final-position
                 (:instance stories260k-fit03-the-reference-ram-at-logit-clear-entry-contains-the-fresh-final-normalization
                            (ell 0)))
           :expand ((:free (block ram) (s14-reference-span 0 0 block ram rom tape)))
           :in-theory (union-theories '(m5d-computational-prefix-at-site natp len
                                        commutativity-of-+ unicity-of-0 fold-consts-in-+
                                        (:e zp) (:e unary--) (:e binary-+))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defthmd s03-the-canonical-normalized-shadow-already-has-the-fresh-keys-and-values
  (let ((tape (tp-get :tape sampled)))
    (implies (and (s03-sampled-core-fresh-shadow-p rom sampled greedy tail shadow dirty)
                  (equal (m5d-reference-cursor greedy)
                         (m5d-logical-cursor (list 1 0 98 0 0 0 0 0 pos pos)))
                  (natp pos) (< pos 128) (equal (len tape) (1+ pos)))
      (m5d-agree *m5d-head-writes* shadow (m5d-full-ram rom tape))))
  :hints (("Goal"
           :use (stories260k-fit03-the-logit-clear-boundary-has-the-canonical-fresh-normalized-state
                 (:instance s03-the-canonical-fresh-normalization-is-the-completed-pc98-block-prefix
                            (tape (tp-get :tape sampled)))
                 (:instance m5d-full-original-fresh-schedule-splits-at-the-fitted-clock-block
                            (pc 98) (ell 0) (limit pos))
                 (:instance m5d-run-plan-append (a (m5d-prior-clock-blocks 98 0 pos))
                            (b (m5d-remaining-plan 98 0 pos pos))
                            (ram nil) (tape (tp-get :tape sampled)))
                 (:instance m5d-agree-self (dirty *m5d-head-writes*) (ram shadow))
                 s03-all-post-normalization-stores-are-within-the-head-scratch-set
                 (:instance m5d-checked-writes (a shadow) (b shadow) (dirty *m5d-head-writes*)
                            (plan (m5d-remaining-plan 98 0 pos pos)) (tape (tp-get :tape sampled)))
                 (:instance s03-head-cache-agreement-is-symmetric (dirty *m5d-head-writes*)
                            (a (m5d-full-ram rom (tp-get :tape sampled))) (b shadow)))
           :in-theory (union-theories '(m5d-hardware-coordinate-p m5d-full-ram
                                        natp (:e <) (:e equal) (:e natp))
                                      (theory 'minimal-theory))
           :do-not-induct t)))

(local (defthmd s03-the-actual-logit-plan-run-is-the-exact-two-block-execution
  (equal (tp-run-plan (s03-cache-frame-logit-plan pos) ram rom tape)
         (tp-run-block 32768 (s03-reference-head-logit-block pos)
           (tp-run-block 512 (s03-reference-head-clear-block pos) ram rom tape) rom tape))
  :hints (("Goal"
           :expand ((tp-run-plan (list (s03-reference-head-clear-block pos) (s03-reference-head-logit-block pos)) ram rom tape)
                    (:free (next) (tp-run-plan (list (s03-reference-head-logit-block pos)) next rom tape))
                    (:free (next) (tp-run-plan nil next rom tape)))
           :use ((:instance s03-the-reference-head-clear-and-logit-blocks-have-the-fixed-512-by-64-schedule (index 0)))
           :in-theory (union-theories '(s03-cache-frame-logit-plan car-cons cdr-cons (:e consp))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(make-event
  (let* ((pins '(append clear macs))
         (tape '(tp-get :tape sampled))
         (ram '(tp-get :ram sampled))
         (after `(tp-get :ram (s03-sampled-reference-after-pins ,pins edge rom sampled)))
         (fresh '(m5d-full-ram rom (tp-get :tape sampled))))
    `(defthmd stories260k-fit03-the-actual-released-head-preserves-a-canonical-keys-and-values-cache-for-the-requested-tape
       (implies (and (s03-sampled-core-fresh-shadow-p rom sampled greedy tail shadow dirty)
                     (equal (m5d-reference-cursor greedy)
                            (m5d-logical-cursor (list 1 0 98 0 0 0 0 0 pos pos)))
                     (natp pos) (< pos 128) (equal (len ,tape) (1+ pos))
                     (subsetp-equal dirty *m5d-head-writes*)
                     (natp edge) (equal (len clear) 4096) (equal (len macs) 262144)
                     (s03-reference-logit-clear-pin-state-p rom pos sampled)
                     (equal (tp-get :index sampled) 0) (equal (tp-get :age sampled) 0)
                     (s03-reference-service-prefix-is-released-and-uncancelled-p ,pins edge rom sampled))
         (m5d-agree *m5d-head-writes* ,after ,fresh))
       :hints (("Goal"
                :use ((:instance s03-the-actual-completed-reference-head-saves-exactly-the-clear-and-tied-mac-result-ram
                                 (s sampled))
                      s03-the-canonical-normalized-shadow-already-has-the-fresh-keys-and-values
                      s03-all-post-normalization-stores-are-within-the-head-scratch-set
                      (:instance m5d-agreement-monotone (a (tp-get :ram greedy)) (b shadow) (larger *m5d-head-writes*))
                      (:instance s03-head-cache-agreement-is-transitive (a ,ram) (b shadow) (c ,fresh)
                                 (dirty *m5d-head-writes*))
                      (:instance s03-the-actual-logit-plan-run-is-the-exact-two-block-execution (ram ,ram) (tape ,tape))
                      (:instance m5d-checked-writes (a ,ram) (b ,fresh)
                                 (plan (s03-cache-frame-logit-plan pos)) (dirty *m5d-head-writes*) (tape ,tape)))
                :in-theory (union-theories '(s03-sampled-core-fresh-shadow-p s03-reference-core-matches-p
                                             s03-reference-core-data m5d-cache-shadow-p car-cons cdr-cons cons-equal)
                                           (theory 'minimal-theory))
                :do-not '(preprocess)
                :do-not-induct t)))))
