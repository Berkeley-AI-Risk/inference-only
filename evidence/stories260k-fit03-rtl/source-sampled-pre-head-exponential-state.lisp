(in-package "SV")
(include-book "source-sampled-pre-head-exponential-prefix-entry"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-exponential-slot"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(local (defthmd s03-a-defined-exponential-word-is-its-64-bit-encoding
  (implies (unsigned-byte-p 31 value)
    (equal (loghead 64 value) value))
  :hints (("Goal"
           :in-theory (enable acl2::loghead-identity unsigned-byte-p integer-range-p)))))

(local (defthmd s03-a-matched-exponential-store-with-the-reference-word-preserves-the-complete-memory
  (b* ((common (s260-source-configuration))
       ((mv next pre &) (s03-work-edge (s03-source-edge-environment prior pin common)))
       ((mv sampled-next & &) (acl2::ts-core-clock rom sampled))
       ((mv greedy-next & &) (acl2::tp-engine rom greedy))
       (cache (acl2::m5d-cache-shadow-step rom greedy shadow dirty))
       (cursor (list 1 0 pc 7 i j k ell pos limit))
       (marks-next (acl2::s03-reference-clock-scratch-marks rom sampled marks))
       (value (cadddr (acl2::s03-sampled-decoded-transaction rom sampled))))
    (implies (and (s03-sampled-pre-head-memory-matches-p prior rom sampled greedy tail shadow dirty marks)
                  (s03-all-marked-scalars-agree-p prior (acl2::tp-get :ram sampled) marks)
                  (equal (s03-pre-head-saved-cursor prior) cursor)
                  (consp (acl2::tp-get :plan sampled)) (member-equal pc '(48 76))
                  (equal (car pin) 1) (equal (s03-head-contact "cancel" pre) 0)
                  (unsigned-byte-p 31 value) (equal (s03-head-contact "result" pre) value))
      (and (equal (s03-head-contact "store" pre) 1)
           (s03-sampled-pre-head-memory-matches-p next rom sampled-next greedy-next tail
               (car cache) (cadr cache) marks-next)
           (s03-all-marked-scalars-agree-p next (acl2::tp-get :ram sampled-next) marks-next))))
  :hints (("Goal"
           :use ((:instance s03-a-fault-free-pre-head-clock-with-a-correct-retirement-preserves-the-complete-memory-invariant
                            (age 7))
                 (:instance s03-a-released-exponential-clock-has-quiet-fault-checks-if-its-issue-response-is-healthy
                            (age 7) (common (s260-source-configuration)))
                 (:instance s03-a-defined-exponential-word-is-its-64-bit-encoding
                            (value (cadddr (acl2::s03-sampled-decoded-transaction rom sampled)))))
           :in-theory (union-theories '(s03-sampled-pre-head-memory-matches-p s03-sampled-source-cursor-aligned-p
                                        member-equal (:e equal) (:e natp) (:e <))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(defthm stories260k-fit03-the-completed-exponential-slot-preserves-the-sampled-memory-invariant
  (b* ((common (s260-source-configuration))
       (rom (acl2::stories260k-fixed-rom))
       ((mv fetched fetch &) (s03-work-edge (s03-source-edge-environment prior fetch-pin common)))
       ((mv requested request &) (s03-work-edge (s03-source-edge-environment fetched request-pin common)))
       ((mv issued issue &) (s03-work-edge (s03-source-edge-environment requested issue-pin common)))
       (held (s03-service-state-after-pins hold-pins issued common))
       ((mv next retirement &) (s03-work-edge (s03-source-edge-environment held retire-pin common)))
       (entry (list 1 0 pc 0 i j k ell pos limit))
       (frame (s03-pre-head-source-and-reference-after-pins
               (list* fetch-pin request-pin issue-pin hold-pins) prior rom sampled greedy shadow dirty 0))
       (sampled-before (cadr frame))
       (greedy-before (caddr frame))
       ((mv sampled-next & &) (acl2::ts-core-clock rom sampled-before))
       ((mv greedy-next & &) (acl2::tp-engine rom greedy-before))
       (cache (acl2::m5d-cache-shadow-step rom greedy-before (cadddr frame) (nth 4 frame)))
       (marks-next (acl2::s03-reference-clock-scratch-marks rom sampled-before marks)))
    (implies (and (member-equal pc '(48 76))
                  (s03-sampled-pre-head-memory-matches-p prior rom sampled greedy tail shadow dirty marks)
                  (s14-progress-domain entry) (equal (s03-pre-head-saved-cursor prior) entry)
                  (consp (acl2::tp-get :plan sampled))
                  (acl2::m5dp-token-list-p (acl2::tp-get :tape sampled))
                  (s03-all-marked-scalars-agree-p prior (acl2::tp-get :ram sampled) marks)
                  (equal (car fetch-pin) 1) (equal (s03-head-contact "cancel" fetch) 0)
                  (s03-exponential-response-safe-p fetch)
                  (equal (car request-pin) 1) (equal (s03-head-contact "cancel" request) 0)
                  (equal (car issue-pin) 1) (equal (s03-head-contact "cancel" issue) 0)
                  (equal (len hold-pins) 4) (s03-released-uncancelled-core-pin-prefix-p hold-pins issued common)
                  (equal (car retire-pin) 1) (equal (s03-head-contact "cancel" retirement) 0))
      (and (equal (s03-head-contact "store" retirement) 1)
           (equal (s03-head-contact "result" retirement)
                  (cadddr (acl2::s03-sampled-decoded-transaction rom sampled)))
           (s03-sampled-pre-head-memory-matches-p next rom sampled-next greedy-next tail
               (car cache) (cadr cache) marks-next)
           (s03-all-marked-scalars-agree-p next (acl2::tp-get :ram sampled-next) marks-next))))
  :hints (("Goal"
           :use (s03-the-matched-released-exponential-issue-receives-the-exact-safe-reference-response
                 stories260k-fit03-a-released-exponential-slot-retires-its-exact-sampled-reference-value
                 s03-the-matched-exponential-fetch-through-hold-keeps-the-sampled-reference-state-aligned
                 (:instance s03-a-matched-exponential-store-with-the-reference-word-preserves-the-complete-memory
                            (rom (acl2::stories260k-fixed-rom)) (pin retire-pin)
                            (prior (car (s03-pre-head-source-and-reference-after-pins
                                         (list* fetch-pin request-pin issue-pin hold-pins) prior
                                         (acl2::stories260k-fixed-rom) sampled greedy shadow dirty 0)))
                            (sampled (cadr (s03-pre-head-source-and-reference-after-pins
                                            (list* fetch-pin request-pin issue-pin hold-pins) prior
                                            (acl2::stories260k-fixed-rom) sampled greedy shadow dirty 0)))
                            (greedy (caddr (s03-pre-head-source-and-reference-after-pins
                                            (list* fetch-pin request-pin issue-pin hold-pins) prior
                                            (acl2::stories260k-fixed-rom) sampled greedy shadow dirty 0)))
                            (shadow (cadddr (s03-pre-head-source-and-reference-after-pins
                                              (list* fetch-pin request-pin issue-pin hold-pins) prior
                                              (acl2::stories260k-fixed-rom) sampled greedy shadow dirty 0)))
                            (dirty (nth 4 (s03-pre-head-source-and-reference-after-pins
                                            (list* fetch-pin request-pin issue-pin hold-pins) prior
                                            (acl2::stories260k-fixed-rom) sampled greedy shadow dirty 0)))))
           :in-theory (set-difference-theories (theory 'minimal-theory) '(mv-nth))
           :do-not '(preprocess)
           :do-not-induct t))
  :rule-classes nil)
