(in-package "SV")
(include-book "source-sampled-complete-head-command"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-released-head-numeric-entry"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-normalization-entry-to-sample"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "std/lists/append" :dir :system))
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(local (defthmd s03-the-first-physical-score-word-is-its-signed-forty-bit-extension
  (implies (consp words)
    (equal (car (s03-signed-score-words words)) (logext 40 (car words))))
  :hints (("Goal"
           :expand ((s03-signed-score-words words))
           :in-theory (e/d (s03-signed-score-words) (logext))))))

(local (defthmd s03-the-in-range-entries-of-the-physical-score-vector-are-signed-forty-bit-words
  (implies (and (natp row) (< row (len words)))
    (signed-byte-p 40 (nth row (s03-signed-score-words words))))
  :hints (("Goal"
           :induct (nth row words)
           :in-theory (e/d (s03-signed-score-words nth len bitops::signed-byte-p-of-logext
                            s03-the-first-physical-score-word-is-its-signed-forty-bit-extension)
                           (logext signed-byte-p integer-range-p))))))

(local (defthmd s03-cross-checking-512-physical-score-words-establishes-the-reference-vector-word-bounds
  (implies (equal (len words) 512)
    (acl2::s03-reference-logit-vector-fits-signed-words-p (s03-signed-score-words words)))
  :hints (("Goal"
           :expand ((acl2::s03-reference-logit-vector-fits-signed-words-p (s03-signed-score-words words)))
           :use ((:instance s03-the-in-range-entries-of-the-physical-score-vector-are-signed-forty-bit-words
                            (row (acl2::s03-reference-logit-vector-fits-signed-words-p-witness
                                   (s03-signed-score-words words)))))
           :in-theory (union-theories '(unsigned-byte-p integer-range-p natp (:e expt) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(make-event
  (b* ((head '(append clear macs))
       (rom '(acl2::stories260k-fixed-rom))
       (common '(s260-source-configuration))
       (tape '(acl2::tp-get :tape sampled))
       (normalized `(acl2::tp-run-plan (acl2::tp-rms :final :x 64 0 pos) ram ,rom ,tape))
       (controls `(s03-sampler-contact-history ,head prior ,common))
       (words `(s03-sampler-observed-write-scores ,controls))
       (ref-vector `(acl2::s03-reference-final-head-score-vector ,rom pos (acl2::tp-get :ram sampled) ,tape))
       (after `(s03-service-state-after-pins ,head prior ,common))
       (sampler `(s03-service-sampler-state ,after))
       (reference `(acl2::s03-sampled-reference-after-pins ,head edge ,rom sampled))
       (cursor-after `(cadddr (s03-run-active-sampler-command-history ,head prior edge ,rom sampled cursor)))
       (base `((natp edge) (true-listp clear) (true-listp macs) (acl2::tp-pins-p ,head)
               (equal (len clear) 4096) (equal (len macs) 262144)
               (equal (s03-head-saved-cursor prior) '(1 98 0 0 0 0))
               (equal (s03-core-saved-fault prior) 0) (equal (car (s03-service-sampler-state prior)) 0)
               (s03-head-command-state-p prior sampled cursor)
               (s03-physical-normalization-matches-reference-p prior ,normalized ,tape)
               (equal (acl2::tp-get :ram sampled) ,normalized)
               (acl2::s03-reference-logit-clear-pin-state-p ,rom pos sampled)
               (equal (acl2::tp-get :index sampled) 0) (equal (acl2::tp-get :age sampled) 0)
               (acl2::s03-reference-service-prefix-is-released-and-uncancelled-p ,head edge ,rom sampled))))
    `(progn
       (local (defthmd s03-the-related-released-head-establishes-the-signed-score-bounds
         (implies (and ,@base)
           (acl2::s03-reference-logit-vector-fits-signed-words-p ,ref-vector))
         :hints (("Goal"
                  :use (stories260k-fit03-a-complete-related-binary-head-releases-every-real-clock-and-preserves-the-command-relation
                        (:instance stories260k-fit03-the-complete-released-physical-head-emits-the-fresh-reference-score-stream
                                   (head ,head) (tape ,tape))
                        (:instance stories260k-fit03-the-measured-score-write-stream-with-the-reference-row-values-is-the-signed-reference-vector
                                   (controls ,controls) (remaining 512) (rom ,rom) (tape ,tape)
                                   (ram (acl2::tp-run-plan (take 6 (acl2::tp-head pos)) ram ,rom ,tape)))
                        (:instance acl2::s03-the-final-reference-score-vector-from-the-normalized-ram-is-the-staged-fresh-head-vector
                                   (acl2::rom ,rom) (acl2::pos pos) (acl2::ram ram) (acl2::tape ,tape))
                        (:instance s03-cross-checking-512-physical-score-words-establishes-the-reference-vector-word-bounds
                                   (words ,words)))
                  :in-theory (union-theories '(acl2::len-of-append acl2::true-listp-of-append
                                               (:e natp) (:e binary-+) (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (defthmd stories260k-fit03-the-complete-related-head-reaches-the-matching-seeded-sampler-with-a-3138-clock-budget
         (implies (and ,@base)
           (and (s03-head-command-state-p ,after ,reference ,cursor-after)
                (equal (s03-head-saved-cursor ,after) '(0 99 0 0 0 0))
                (s03-sampler-numeric-registers-match-p ,sampler ,reference)
                (s03-sampled-numeric-timing-cut-ready-p ,sampler)
                (acl2::s03-reference-sampler-timing-ready-p ,reference)
                (equal (s03-saved-local-sampler-clock-budget ,sampler) 3138)
                (equal (acl2::s03-reference-sampler-clocks-left ,reference) 3138)))
         :hints (("Goal"
                  :use (s03-the-related-released-head-establishes-the-signed-score-bounds
                        stories260k-fit03-a-complete-related-binary-head-releases-every-real-clock-and-preserves-the-command-relation
                        stories260k-fit03-the-released-head-enters-a-numeric-sampler-related-at-the-same-seeded-generator
                        (:instance s03-aligned-command-state-gives-the-reference-seed-and-generator-directly-from-the-sampler
                                   (saved prior)))
                  :in-theory (union-theories '(s03-head-command-state-p (:e equal)) (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))))
