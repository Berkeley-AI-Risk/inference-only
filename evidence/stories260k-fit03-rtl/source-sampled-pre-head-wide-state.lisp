(in-package "SV")
(include-book "source-sampled-pre-head-wide-slot"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-fast-slot-frame"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defthm stories260k-fit03-the-completed-wide-product-slot-preserves-the-sampled-memory-invariant
  (b* ((common (s260-source-configuration))
       (rom (acl2::stories260k-fixed-rom))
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
       (marks-next (acl2::s03-reference-clock-scratch-marks rom sampled-before marks)))
    (implies (and (s03-sampled-pre-head-memory-matches-p prior rom sampled greedy tail shadow dirty marks)
                  (s14-progress-domain entry) (equal (s03-pre-head-saved-cursor prior) entry)
                  (consp (acl2::tp-get :plan sampled)) (natp pc) (< pc 98)
                  (s03-all-marked-scalars-agree-p prior (acl2::tp-get :ram sampled) marks)
                  (acl2::m5dp-token-list-p (acl2::tp-get :tape sampled))
                  (member-equal code '(5 6 7)) (not (s03-pre-head-projection-site-p pc))
                  (equal (car fetch-pin) 1) (equal (s03-head-contact "cancel" fetch) 0)
                  (equal (car wait-pin) 1) (equal (s03-head-contact "cancel" wait) 0)
                  (consp work-pins) (true-listp work-pins) (equal (len work-pins) 5)
                  (s03-released-uncancelled-core-pin-prefix-p work-pins waited common)
                  (equal (car retire-pin) 1) (equal (s03-head-contact "cancel" retirement) 0))
      (and (s03-sampled-pre-head-memory-matches-p next rom sampled-next greedy-next tail
               (car cache) (cadr cache) marks-next)
           (s03-all-marked-scalars-agree-p next (acl2::tp-get :ram sampled-next) marks-next))))
  :hints (("Goal"
           :use (stories260k-fit03-a-released-wide-pre-head-slot-retires-its-exact-sampled-reference-value
                 (:instance s03-a-correct-fast-slot-after-fetch-and-wait-preserves-the-sampled-memory-invariant
                            (rom (acl2::stories260k-fixed-rom))))
           :in-theory (union-theories '(member-equal (:e equal)) (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))
  :rule-classes nil)
