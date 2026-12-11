(in-package "SV")
(include-book "source-sampled-pre-head-fast-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-simple-slot"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-the-simple-opcodes-exclude-the-exponential-and-iterative-engines
  (implies (member-equal code '(0 3 4 8 10 12 13))
    (not (member-equal code '(2 9 11))))
  :hints (("Goal" :in-theory (enable member-equal)))))

(local (defthmd s03-three-released-work-edges-compose-with-the-remaining-pin-prefix
  (b* (((mv fetched fetch &) (s03-work-edge (s03-source-edge-environment prior fetch-pin common)))
       ((mv waited wait &) (s03-work-edge (s03-source-edge-environment fetched wait-pin common)))
       ((mv issued issue &) (s03-work-edge (s03-source-edge-environment waited issue-pin common)))
       (pins (list* fetch-pin wait-pin issue-pin hold-pins)))
    (and (equal (len pins) (+ 3 (len hold-pins)))
         (equal (s03-service-state-after-pins pins prior common)
                (s03-service-state-after-pins hold-pins issued common))
         (implies (and (equal (car fetch-pin) 1) (equal (s03-head-contact "cancel" fetch) 0)
                       (equal (car wait-pin) 1) (equal (s03-head-contact "cancel" wait) 0)
                       (equal (car issue-pin) 1) (equal (s03-head-contact "cancel" issue) 0)
                       (s03-released-uncancelled-core-pin-prefix-p hold-pins issued common))
           (s03-released-uncancelled-core-pin-prefix-p pins prior common))))
  :hints (("Goal"
           :use ((:instance s03-physical-work-and-configured-clocks-have-the-same-saved-successor (pins fetch-pin))
                 (:instance s03-physical-work-and-configured-clocks-have-the-same-saved-successor
                            (prior (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior fetch-pin common))))
                            (pins wait-pin))
                 (:instance s03-physical-work-and-configured-clocks-have-the-same-saved-successor
                            (prior (mv-nth 0 (s03-work-edge (s03-source-edge-environment
                                      (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior fetch-pin common)))
                                      wait-pin common))))
                            (pins issue-pin)))
           :in-theory (union-theories '(s03-service-state-after-pins s03-released-uncancelled-core-pin-prefix-p
                                        len endp car-cons cdr-cons acl2::associativity-of-+
                                        (:e binary-+) (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defthm stories260k-fit03-the-completed-simple-pre-head-instruction-preserves-the-sampled-memory-invariant
  (b* ((common (s260-source-configuration))
       (rom (acl2::stories260k-fixed-rom))
       ((mv fetched fetch &) (s03-work-edge (s03-source-edge-environment prior fetch-pin common)))
       ((mv waited wait &) (s03-work-edge (s03-source-edge-environment fetched wait-pin common)))
       ((mv issued issue &) (s03-work-edge (s03-source-edge-environment waited issue-pin common)))
       (held (s03-service-state-after-pins hold-pins issued common))
       ((mv next retirement &) (s03-work-edge (s03-source-edge-environment held retire-pin common)))
       (entry (list 1 0 pc 0 i j k ell pos limit))
       (code (car (s14-progress-decode pc pos)))
       (before-store (s03-pre-head-source-and-reference-after-pins
                       (list* fetch-pin wait-pin issue-pin hold-pins) prior rom sampled greedy shadow dirty 0))
       (sampled-before (cadr before-store))
       (greedy-before (caddr before-store))
       ((mv sampled-next & &) (acl2::ts-core-clock rom sampled-before))
       ((mv greedy-next & &) (acl2::tp-engine rom greedy-before))
       (cache (acl2::m5d-cache-shadow-step rom greedy-before (cadddr before-store) (nth 4 before-store)))
       (marks-next (acl2::s03-reference-clock-scratch-marks rom sampled-before marks)))
    (implies (and (s03-sampled-pre-head-memory-matches-p prior rom sampled greedy tail shadow dirty marks)
                  (s03-all-marked-scalars-agree-p prior (acl2::tp-get :ram sampled) marks)
                  (acl2::m5dp-token-list-p (acl2::tp-get :tape sampled))
                  (equal (s03-pre-head-saved-cursor prior) entry)
                  (consp (acl2::tp-get :plan sampled)) (posp pc) (< pc 98)
                  (member-equal code '(0 3 4 8 10 12 13))
                  (equal (car fetch-pin) 1) (equal (s03-head-contact "cancel" fetch) 0)
                  (equal (car wait-pin) 1) (equal (s03-head-contact "cancel" wait) 0)
                  (equal (car issue-pin) 1) (equal (s03-head-contact "cancel" issue) 0)
                  (equal (len hold-pins) 4) (s03-released-uncancelled-core-pin-prefix-p hold-pins issued common)
                  (equal (car retire-pin) 1) (equal (s03-head-contact "cancel" retirement) 0))
      (and (s03-sampled-pre-head-memory-matches-p next rom sampled-next greedy-next tail
               (car cache) (cadr cache) marks-next)
           (s03-all-marked-scalars-agree-p next (acl2::tp-get :ram sampled-next) marks-next))))
  :hints (("Goal"
           :use ((:instance s03-the-simple-opcodes-exclude-the-exponential-and-iterative-engines
                            (code (car (s14-progress-decode pc pos))))
                 (:instance s03-three-released-work-edges-compose-with-the-remaining-pin-prefix
                            (common (s260-source-configuration)))
                 (:instance stories260k-fit03-every-released-fast-pre-retirement-prefix-preserves-the-sampled-transaction-and-memory-relation
                            (rom (acl2::stories260k-fixed-rom)) (age 0)
                            (pins (list* fetch-pin wait-pin issue-pin hold-pins)))
                 stories260k-fit03-a-released-simple-instruction-after-tape-intake-retires-its-sampled-reference-value
                 (:instance s03-a-released-fast-pre-head-clock-preserves-complete-memory-with-a-correct-retirement-value
                            (prior (car (s03-pre-head-source-and-reference-after-pins
                                         (list* fetch-pin wait-pin issue-pin hold-pins)
                                         prior (acl2::stories260k-fixed-rom) sampled greedy shadow dirty 0)))
                            (rom (acl2::stories260k-fixed-rom))
                            (sampled (cadr (s03-pre-head-source-and-reference-after-pins
                                             (list* fetch-pin wait-pin issue-pin hold-pins)
                                             prior (acl2::stories260k-fixed-rom) sampled greedy shadow dirty 0)))
                            (greedy (caddr (s03-pre-head-source-and-reference-after-pins
                                             (list* fetch-pin wait-pin issue-pin hold-pins)
                                             prior (acl2::stories260k-fixed-rom) sampled greedy shadow dirty 0)))
                            (shadow (cadddr (s03-pre-head-source-and-reference-after-pins
                                              (list* fetch-pin wait-pin issue-pin hold-pins)
                                              prior (acl2::stories260k-fixed-rom) sampled greedy shadow dirty 0)))
                            (dirty (nth 4 (s03-pre-head-source-and-reference-after-pins
                                            (list* fetch-pin wait-pin issue-pin hold-pins)
                                            prior (acl2::stories260k-fixed-rom) sampled greedy shadow dirty 0)))
                            (pin retire-pin) (age 7)))
           :in-theory (union-theories '(natp posp (:e equal) (:e <) (:e binary-+)) (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
