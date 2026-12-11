(in-package "SV")
(include-book "source-head-reference-score-stream"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampler-result-commit"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defthmd s03-the-sampler-measures-the-score-write-triple-in-its-control-row
  (equal (take 3 (nthcdr 4 (s03-measured-paths *s03-sampler-service-paths* pre)))
         (s03-measured-paths '("score_write" "score_index" "score") pre))
  :hints (("Goal" :in-theory (enable s03-measured-paths take nthcdr))))

(defthmd s03-sampler-contact-history-after-an-appended-prefix-uses-the-actual-saved-state
  (equal (s03-sampler-contact-history (append prefix suffix) prior common)
         (append (s03-sampler-contact-history prefix prior common)
                 (s03-sampler-contact-history suffix
                                        (s03-service-state-after-pins prefix prior common) common)))
  :hints (("Goal"
           :induct (s03-service-state-after-pins prefix prior common)
           :in-theory (e/d (s03-sampler-contact-history s03-service-state-after-pins)
                           (s03-measured-paths s03-configured-source-edge)))))

(local (defthmd s03-a-control-prefix-with-no-score-writes-does-not-consume-reference-logits
  (implies (equal (len (s03-sampler-observed-write-indices prefix)) 0)
    (equal (s03-measured-score-stream-matches-logits-p (append prefix tail) remaining ram rom tape)
           (s03-measured-score-stream-matches-logits-p tail remaining ram rom tape)))
  :hints (("Goal"
           :induct (len prefix)
           :in-theory (e/d (s03-sampler-observed-write-indices s03-measured-score-stream-matches-logits-p len)
                           (acl2::tp-read logext unsigned-byte-p))))))

(defthm stories260k-fit03-one-physical-retirement-after-a-quiet-prefix-consumes-one-reference-score
  (b* (((list write index word) (take 3 (nthcdr 4 final))))
    (implies (and (equal (len (s03-sampler-observed-write-indices quiet)) 0)
                  (equal write 1) (posp remaining)
                  (equal index (- 512 remaining))
                  (unsigned-byte-p 40 word)
                  (equal (logext 40 word) (acl2::tp-read (list :logit index) ram rom tape)))
      (equal (s03-measured-score-stream-matches-logits-p (append quiet (cons final tail)) remaining ram rom tape)
             (s03-measured-score-stream-matches-logits-p tail (1- remaining) ram rom tape))))
  :hints (("Goal"
           :use ((:instance s03-a-control-prefix-with-no-score-writes-does-not-consume-reference-logits
                            (prefix quiet) (tail (cons final tail))))
           :in-theory (e/d (s03-measured-score-stream-matches-logits-p take nthcdr)
                           (s03-sampler-observed-write-indices acl2::tp-read logext
                            unsigned-byte-p integer-range-p))))
  :rule-classes nil)
