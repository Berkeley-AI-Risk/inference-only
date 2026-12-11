(in-package "SV")
(include-book "source-sampled-sampler-entry-rows"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reference-sampled-head-maximum"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "reference-sampled-bank-bounds"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "centaur/bitops/ihsext-basics" :dir :system))
(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthmd s03-the-reference-head-prefix-installs-the-signed-physical-vector
  (implies (acl2::s03-reference-head-score-prefix-p 512 (s03-signed-score-words scores) sampled)
    (s03-reference-sampler-starts-with-the-signed-score-vector-p sampled scores))
  :hints (("Goal"
           :expand ((s03-reference-sampler-starts-with-the-signed-score-vector-p sampled scores))
           :use ((:instance acl2::s03-reference-head-score-prefix-p-necc
                            (acl2::count 512) (acl2::scores (s03-signed-score-words scores)) (acl2::sampled sampled)
                            (acl2::probe (s03-reference-sampler-starts-with-the-signed-score-vector-p-witness sampled scores))))
           :in-theory (union-theories '(unsigned-byte-p integer-range-p natp (:e expt) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(local (defthmd s03-a-complete-reference-score-prefix-initializes-the-reference-sampler-bank-bound
  (implies (and (acl2::s03-reference-head-score-prefix-p 512 scores sampled)
                (equal (acl2::tp-get :phase sampled) :read-score)
                (equal (acl2::tp-get :row sampled) 0))
    (acl2::s03-reference-sampler-bank-bounds-p sampled))
  :hints (("Goal"
           :expand ((acl2::s03-reference-sampler-bank-bounds-p sampled))
           :use ((:instance acl2::s03-reference-head-score-prefix-p-necc
                            (acl2::count 512) (acl2::scores scores) (acl2::sampled sampled)
                            (acl2::probe (acl2::s03-reference-sampler-bank-bounds-p-witness sampled))))
           :in-theory (union-theories '(acl2::s03-reference-sampler-logit-address-p unsigned-byte-p integer-range-p
                                        member-equal natp (:e nfix) (:e expt) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(local (defthmd s03-each-packed-score-produces-one-signed-score
  (equal (len (s03-signed-score-words scores)) (len scores))
  :hints (("Goal"
           :induct (s03-signed-score-words scores)
           :in-theory (enable s03-signed-score-words len)))))

(local (defthmd s03-the-signed-score-vector-is-a-proper-list
  (true-listp (s03-signed-score-words scores))
  :hints (("Goal"
           :induct (s03-signed-score-words scores)
           :in-theory (enable s03-signed-score-words true-listp)))))

(defthmd stories260k-fit03-the-physical-sampler-and-reference-head-agree-at-entry-on-all-scores-the-maximum-and-initial-total
  (b* ((reference (acl2::s03-sampled-reference-after-pins pins edge rom sampled))
       (signed (s03-signed-score-words scores)))
    (implies (and (s03-local-sampling-entry-p scores saved)
                  (acl2::s03-reference-logit-retirement-history-p pins edge rom sampled 0 signed))
      (and (s03-packed-sampler-rows-match-reference-p (nth 4 saved) reference)
           (acl2::s03-reference-sampler-bank-bounds-p reference)
           (equal (acl2::tp-get :phase reference) :read-score)
           (equal (acl2::tp-get :row reference) (nth 1 saved))
           (equal (acl2::tp-get :total reference) (nth 7 saved))
           (equal (nth 3 saved) (loghead 40 (acl2::tp-get :maximum reference)))
           (signed-byte-p 40 (acl2::tp-get :maximum reference)))))
  :hints (("Goal"
           :use ((:instance acl2::stories260k-fit03-the-released-ordered-reference-head-pins-install-all-512-signed-scores-and-start-sampling
                            (acl2::pins pins) (acl2::edge edge) (acl2::rom rom) (acl2::sampled sampled)
                            (acl2::scores (s03-signed-score-words scores)))
                 (:instance acl2::s03-the-completed-reference-head-pin-history-saves-the-exact-maximum-of-the-512-logits
                            (acl2::pins pins) (acl2::edge edge) (acl2::rom rom) (acl2::sampled sampled)
                            (acl2::count 0) (acl2::scores (s03-signed-score-words scores)))
                 (:instance s03-the-reference-head-prefix-installs-the-signed-physical-vector
                            (sampled (acl2::s03-sampled-reference-after-pins pins edge rom sampled)))
                 (:instance s03-a-complete-reference-score-prefix-initializes-the-reference-sampler-bank-bound
                            (scores (s03-signed-score-words scores))
                            (sampled (acl2::s03-sampled-reference-after-pins pins edge rom sampled)))
                 (:instance stories260k-fit03-a-prepared-physical-score-bank-and-the-same-signed-reference-scores-agree-at-all-512-rows
                            (sampled (acl2::s03-sampled-reference-after-pins pins edge rom sampled))))
           :in-theory (union-theories '(s03-local-sampling-entry-p s03-local-mass-pass-ready-p
                                        s03-each-packed-score-produces-one-signed-score s03-the-signed-score-vector-is-a-proper-list
                                        acl2::take-of-len-free acl2::list-fix-when-true-listp bitops::cancel-logext-under-loghead
                                        acl2::loghead-identity bitops::signed-byte-p-of-logext (:e posp) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
