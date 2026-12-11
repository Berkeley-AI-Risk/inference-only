(in-package "SV")
(include-book "source-sampled-pre-head-fast-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-two-released-work-edges-compose-with-the-remaining-pin-prefix
  (b* (((mv fetched fetch &) (s03-work-edge (s03-source-edge-environment prior fetch-pin common)))
       ((mv waited wait &) (s03-work-edge (s03-source-edge-environment fetched wait-pin common)))
       (pins (list* fetch-pin wait-pin work-pins)))
    (and (equal (len pins) (+ 2 (len work-pins)))
         (equal (s03-service-state-after-pins pins prior common)
                (s03-service-state-after-pins work-pins waited common))
         (implies (and (equal (car fetch-pin) 1) (equal (s03-head-contact "cancel" fetch) 0)
                       (equal (car wait-pin) 1) (equal (s03-head-contact "cancel" wait) 0)
                       (s03-released-uncancelled-core-pin-prefix-p work-pins waited common))
           (s03-released-uncancelled-core-pin-prefix-p pins prior common))))
  :hints (("Goal"
           :use ((:instance s03-physical-work-and-configured-clocks-have-the-same-saved-successor (pins fetch-pin))
                 (:instance s03-physical-work-and-configured-clocks-have-the-same-saved-successor
                            (prior (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior fetch-pin common))))
                            (pins wait-pin)))
           :in-theory (union-theories '(s03-service-state-after-pins s03-released-uncancelled-core-pin-prefix-p
                                        len endp car-cons cdr-cons acl2::associativity-of-+
                                        (:e binary-+) (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defthmd s03-a-correct-fast-slot-after-fetch-and-wait-preserves-the-sampled-memory-invariant
  (b* ((common (s260-source-configuration))
       ((mv fetched fetch &) (s03-work-edge (s03-source-edge-environment prior fetch-pin common)))
       ((mv waited wait &) (s03-work-edge (s03-source-edge-environment fetched wait-pin common)))
       (held (s03-service-state-after-pins work-pins waited common))
       ((mv next retirement &) (s03-work-edge (s03-source-edge-environment held retire-pin common)))
       (entry (list 1 0 pc 0 i j k ell pos limit))
       (code (car (s14-progress-decode pc pos)))
       (before-store (s03-pre-head-source-and-reference-after-pins
                       (list* fetch-pin wait-pin work-pins) prior rom sampled greedy shadow dirty 0))
       (sampled-before (cadr before-store))
       (greedy-before (caddr before-store))
       ((mv sampled-next & &) (acl2::ts-core-clock rom sampled-before))
       ((mv greedy-next & &) (acl2::tp-engine rom greedy-before))
       (cache (acl2::m5d-cache-shadow-step rom greedy-before (cadddr before-store) (nth 4 before-store)))
       (marks-next (acl2::s03-reference-clock-scratch-marks rom sampled-before marks))
       (value (cadddr (acl2::s03-sampled-decoded-transaction rom sampled))))
    (implies (and (s03-sampled-pre-head-memory-matches-p prior rom sampled greedy tail shadow dirty marks)
                  (s03-all-marked-scalars-agree-p prior (acl2::tp-get :ram sampled) marks)
                  (equal (s03-pre-head-saved-cursor prior) entry)
                  (consp (acl2::tp-get :plan sampled)) (natp pc) (< pc 98)
                  (not (member-equal code '(2 9 11)))
                  (equal (car fetch-pin) 1) (equal (s03-head-contact "cancel" fetch) 0)
                  (equal (car wait-pin) 1) (equal (s03-head-contact "cancel" wait) 0)
                  (equal (len work-pins) 5) (s03-released-uncancelled-core-pin-prefix-p work-pins waited common)
                  (equal (car retire-pin) 1) (equal (s03-head-contact "cancel" retirement) 0)
                  (equal (s03-head-contact "result" retirement) (loghead 64 value)))
      (and (s03-sampled-pre-head-memory-matches-p next rom sampled-next greedy-next tail
               (car cache) (cadr cache) marks-next)
           (s03-all-marked-scalars-agree-p next (acl2::tp-get :ram sampled-next) marks-next))))
  :hints (("Goal"
           :use ((:instance s03-two-released-work-edges-compose-with-the-remaining-pin-prefix
                            (common (s260-source-configuration)))
                 (:instance stories260k-fit03-every-released-fast-pre-retirement-prefix-preserves-the-sampled-transaction-and-memory-relation
                            (age 0) (pins (list* fetch-pin wait-pin work-pins)))
                 (:instance s03-a-released-fast-pre-head-clock-preserves-complete-memory-with-a-correct-retirement-value
                            (prior (car (s03-pre-head-source-and-reference-after-pins
                                         (list* fetch-pin wait-pin work-pins) prior rom sampled greedy shadow dirty 0)))
                            (sampled (cadr (s03-pre-head-source-and-reference-after-pins
                                             (list* fetch-pin wait-pin work-pins) prior rom sampled greedy shadow dirty 0)))
                            (greedy (caddr (s03-pre-head-source-and-reference-after-pins
                                             (list* fetch-pin wait-pin work-pins) prior rom sampled greedy shadow dirty 0)))
                            (shadow (cadddr (s03-pre-head-source-and-reference-after-pins
                                              (list* fetch-pin wait-pin work-pins) prior rom sampled greedy shadow dirty 0)))
                            (dirty (nth 4 (s03-pre-head-source-and-reference-after-pins
                                            (list* fetch-pin wait-pin work-pins) prior rom sampled greedy shadow dirty 0)))
                            (pin retire-pin) (age 7)))
           :in-theory (union-theories '((:e natp) (:e equal) (:e <) (:e binary-+)) (theory 'minimal-theory))
           :do-not-induct t)))
