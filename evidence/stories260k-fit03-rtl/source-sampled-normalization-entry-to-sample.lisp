(in-package "SV")
(include-book "source-sampled-normalization-entry-bank"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-normalization-to-fresh-sample"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-reset-state"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-the-physical-command-generator-words-are-the-saved-sampler-projection
  (equal (s03-saved-seed-and-generator saved)
         (s03-local-sampler-generator (s03-service-sampler-state saved)))
  :hints (("Goal"
           :use ((:instance s03-four-generator-projections-commute-with-the-local-sampler-evaluation
                            (expressions *s03-source-sampler-state-expressions*) (env saved)))
           :in-theory (union-theories '(s03-saved-seed-and-generator s03-service-sampler-state
                                        (:e s03-work-low-equations) (:e s03-local-sampler-generator)
                                        (:e len) (:e <))
                                      (theory 'minimal-theory))))))

(defthmd s03-aligned-command-state-gives-the-reference-seed-and-generator-directly-from-the-sampler
  (let ((regs (s03-service-sampler-state saved)))
    (implies (and (s03-service-command-state-matches-reference-p saved sampled)
                  (s03-seed-word-tuple-defined-p (s03-saved-seed-and-generator saved)))
      (and (equal (list (nth 11 regs) (nth 12 regs))
                  (acl2::ts-initial (acl2::tp-get :seed sampled)))
           (equal (list (nth 13 regs) (nth 14 regs)) (acl2::tp-get :rng sampled))
           (s03-local-sampler-generator-defined-p regs))))
  :hints (("Goal"
           :use (s03-the-physical-command-generator-words-are-the-saved-sampler-projection)
           :in-theory (union-theories '(s03-service-command-state-matches-reference-p
                                        s03-local-sampler-generator s03-seed-word-tuple-defined-p
                                        s03-local-sampler-generator-defined-p acl2::ts-initial
                                        binary-append nth car-cons cdr-cons cons-equal len
                                        (:e zp) (:e binary-+) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))

(make-event
  (b* ((rom '(acl2::stories260k-fixed-rom))
       (common '(s260-source-configuration))
       (tape '(acl2::tp-get :tape sampled))
       (rng '(acl2::tp-get :rng sampled))
       (sample `(acl2::ts-fresh-sample ,rom ,tape ,rng))
       (cursor '(list 1 0 90 0 0 0 0 0 pos pos))
       (head-entry `(s03-service-state-after-pins normalization prior ,common))
       (prepared `(s03-service-state-after-pins head ,head-entry ,common))
       (sampling-run '(append sampling (list last-pins)))
       (at-commit `(s03-service-state-after-pins (append head sampling) ,head-entry ,common))
       (after `(s03-service-state-after-pins (append head ,sampling-run) ,head-entry ,common))
       (env `(s03-source-edge-environment ,at-commit last-pins ,common))
       (pre `(mv-nth 1 (s03-work-edge ,env)))
       (post `(mv-nth 2 (s03-work-edge ,env)))
       (ports `(s03-measured-tape-primitive-inputs ,pre))
       (length `(svex-env-lookup "length" ,pre))
       (read `(svex-env-lookup "re" ,ports))
       (tape-position `(svex-env-lookup "pos" ,ports))
       (sampler '(s03-service-sampler-state prior)))
    `(defthmd stories260k-fit03-a-matched-pre-head-state-at-final-normalization-produces-the-fresh-seeded-sample
       (implies (and (s03-sampled-pre-head-memory-matches-p prior ,rom sampled greedy tail shadow dirty marks)
                     (equal (s03-pre-head-saved-cursor prior) ,cursor)
                     (equal (len tail) 2) (subsetp-equal dirty acl2::*m5d-head-writes*)
                     (consp ,tape) (<= (len ,tape) 128) (acl2::m5dp-token-list-p ,tape)
                     (s03-service-command-state-matches-reference-p prior sampled)
                     (s03-seed-word-tuple-defined-p (s03-saved-seed-and-generator prior))
                     (s03-typed-sampler-registers-p ,sampler) (equal (car ,sampler) 0)
                     (s03-typed-idle-engine-p :root (s03-iterative-engine-saved :root prior))
                     (s03-typed-idle-engine-p :divider (s03-iterative-engine-saved :divider prior))
                     (true-listp normalization) (equal (len normalization) 10384)
                     (s03-released-uncancelled-core-pin-prefix-p normalization prior ,common)
                     (s03-before-head-each-core-clock-is-busy-p normalization prior ,common)
                     (true-listp head) (equal (len head) 266240)
                     (mv-nth 2 (s03-run-measured-head-score-clocks head ,head-entry ,common))
                     (equal (len sampling) 3137)
                     (s03-released-uncleared-sampling-pin-prefix-p ,sampling-run ,prepared ,common)
                     (bitp (car last-pins)) (bitp (cadr last-pins)) (unsigned-byte-p 11 probe)
                     (unsigned-byte-p 8 ,length) (equal ,length (len ,tape))
                     (bitp ,read) (implies (equal ,read 1) (unsigned-byte-p 7 ,tape-position)))
         (and (equal (s03-measured-paths '("winner" "done") (mv-nth 1 (s03-source-edge ,env)))
                     (list (car ,sample) 1))
              (equal (s260-physical-tape-word probe (car (s03-measured-paths *s03-tape-next-ports* ,post)))
                     (if (equal probe (len ,tape)) (car ,sample)
                       (s260-physical-tape-word probe (svex-env-lookup "ram" ,ports))))
              (equal (s03-saved-seed-and-generator ,after)
                     (append (acl2::ts-initial (acl2::tp-get :seed sampled)) (cadr ,sample)))))
       :hints (("Goal"
                :use (stories260k-fit03-the-reached-physical-final-normalization-entry-has-the-fresh-activation-bank
                      (:instance s03-aligned-command-state-gives-the-reference-seed-and-generator-directly-from-the-sampler
                                 (saved prior))
                      (:instance stories260k-fit03-a-released-physical-normalization-head-and-sampler-commit-the-fresh-reference-sample-from-the-matching-activation-bank
                                 (tape ,tape) (lane 0)))
                :in-theory (union-theories '(s03-sampled-pre-head-memory-matches-p s03-sampled-source-cursor-aligned-p
                                             (:e equal))
                                           (theory 'minimal-theory))
                :do-not '(preprocess)
                :do-not-induct t)))))
