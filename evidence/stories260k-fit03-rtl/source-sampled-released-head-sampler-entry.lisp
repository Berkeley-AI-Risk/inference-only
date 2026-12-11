(in-package "SV")
(include-book "source-head-complete-score-stream"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-head-prepared-sampler"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-head-sampler-correspondence"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reference-sampled-head-score-vector-binding"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))
(local (include-book "std/lists/append" :dir :system))

(local (defthmd s03-the-first-signed-score-is-the-sign-extension-of-the-first-word
  (implies (consp scores)
    (equal (car (s03-signed-score-words scores)) (logext 40 (car scores))))
  :hints (("Goal"
           :expand ((s03-signed-score-words scores))
           :in-theory (e/d (s03-signed-score-words) (logext))))))

(local (defthmd s03-an-observed-score-has-a-signed-forty-bit-interpretation-at-every-valid-index
  (implies (and (natp row) (< row (len scores)))
    (signed-byte-p 40 (nth row (s03-signed-score-words scores))))
  :hints (("Goal"
           :induct (nth row scores)
           :in-theory (e/d (s03-signed-score-words nth len bitops::signed-byte-p-of-logext
                            s03-the-first-signed-score-is-the-sign-extension-of-the-first-word)
                           (logext signed-byte-p integer-range-p))))))

(local (defthmd s03-all-512-observed-scores-have-signed-forty-bit-interpretations
  (implies (equal (len scores) 512)
    (acl2::s03-reference-logit-vector-fits-signed-words-p (s03-signed-score-words scores)))
  :hints (("Goal"
           :expand ((acl2::s03-reference-logit-vector-fits-signed-words-p (s03-signed-score-words scores)))
           :use ((:instance s03-an-observed-score-has-a-signed-forty-bit-interpretation-at-every-valid-index
                            (row (acl2::s03-reference-logit-vector-fits-signed-words-p-witness
                                   (s03-signed-score-words scores)))))
           :in-theory (union-theories '(unsigned-byte-p integer-range-p natp (:e expt) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(make-event
  (b* ((rom '(acl2::stories260k-fixed-rom))
       (common '(s260-source-configuration))
       (head '(append clear macs))
       (tape '(acl2::tp-get :tape sampled))
       (normalized `(acl2::tp-run-plan (acl2::tp-rms :final :x 64 0 pos) ram ,rom ,tape))
       (controls `(s03-sampler-contact-history ,head prior ,common))
       (scores `(s03-sampler-observed-write-scores ,controls))
       (saved `(s03-service-sampler-state (s03-service-state-after-pins ,head prior ,common)))
       (mac-entry `(acl2::s03-sampled-reference-after-pins clear edge ,rom sampled))
       (ref-end `(acl2::s03-sampled-reference-after-pins ,head edge ,rom sampled)))
    `(defthmd stories260k-fit03-the-released-physical-and-reference-head-histories-establish-the-same-sampler-entry
       (implies (and (natp edge) (true-listp clear) (true-listp macs)
                     (equal (len clear) 4096) (equal (len macs) 262144)
                     (equal (s03-head-saved-cursor prior) '(1 98 0 0 0 0))
                     (equal (s03-core-saved-fault prior) 0)
                     (mv-nth 2 (s03-run-measured-head-score-clocks ,head prior ,common))
                     (equal (car (s03-service-sampler-state prior)) 0)
                     (s03-physical-normalization-matches-reference-p prior ,normalized ,tape)
                     (unsigned-byte-p 64 (nth 13 ,saved)) (unsigned-byte-p 64 (nth 14 ,saved))
                     (acl2::s03-reference-logit-clear-pin-state-p ,rom pos sampled)
                     (equal (acl2::tp-get :index sampled) 0) (equal (acl2::tp-get :age sampled) 0)
                     (equal (acl2::tp-get :ram sampled) ,normalized)
                     (acl2::s03-reference-service-prefix-is-released-and-uncancelled-p ,head edge ,rom sampled))
         (and (s03-local-sampling-entry-p ,scores ,saved)
              (s03-packed-sampler-rows-match-reference-p (nth 4 ,saved) ,ref-end)
              (acl2::s03-reference-sampler-bank-bounds-p ,ref-end)
              (equal (acl2::tp-get :phase ,ref-end) :read-score)
              (equal (acl2::tp-get :row ,ref-end) (nth 1 ,saved))
              (equal (acl2::tp-get :total ,ref-end) (nth 7 ,saved))
              (equal (nth 3 ,saved) (loghead 40 (acl2::tp-get :maximum ,ref-end)))
              (signed-byte-p 40 (acl2::tp-get :maximum ,ref-end))))
       :hints (("Goal"
                :use ((:instance stories260k-fit03-the-complete-released-physical-head-emits-the-fresh-reference-score-stream
                                 (head ,head) (tape ,tape))
                      (:instance stories260k-fit03-the-measured-score-write-stream-with-the-reference-row-values-is-the-signed-reference-vector
                                 (controls ,controls) (remaining 512) (rom ,rom) (tape ,tape)
                                 (ram (acl2::tp-run-plan (take 6 (acl2::tp-head pos)) ram ,rom ,tape)))
                      (:instance stories260k-fit03-the-complete-released-logit-head-parks-the-core-and-prepares-the-observed-scores
                                 (pins ,head) (common ,common))
                      (:instance s03-all-512-observed-scores-have-signed-forty-bit-interpretations (scores ,scores))
                      (:instance acl2::s03-the-final-reference-score-vector-from-the-normalized-ram-is-the-staged-fresh-head-vector
                                 (acl2::ram ram) (acl2::rom ,rom) (acl2::pos pos) (acl2::tape ,tape))
                      (:instance acl2::s03-the-actual-released-reference-head-clear-and-mac-pins-retire-the-staged-model-scores
                                 (acl2::s sampled) (acl2::rom ,rom) (acl2::pos pos) (acl2::edge edge)
                                 (acl2::clear clear) (acl2::macs macs))
                      (:instance acl2::s03-reference-state-after-appended-pins-resumes-the-suffix-at-the-exact-boundary
                                 (acl2::s sampled) (acl2::rom ,rom) (acl2::edge edge)
                                 (acl2::prefix clear) (acl2::suffix macs))
                      (:instance stories260k-fit03-the-physical-sampler-and-reference-head-agree-at-entry-on-all-scores-the-maximum-and-initial-total
                                 (scores ,scores) (saved ,saved) (sampled ,mac-entry)
                                 (pins macs) (edge (+ edge 4096)) (rom ,rom)))
                :in-theory (union-theories '(acl2::len-of-append acl2::true-listp-of-append
                                             (:e natp) (:e binary-+) (:e equal))
                                           (theory 'minimal-theory))
                :do-not '(preprocess)
                :do-not-induct t)))))
