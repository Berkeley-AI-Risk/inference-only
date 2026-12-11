(in-package "SV")
(include-book "source-sampled-pre-head-projection-slot"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-fast-slot-frame"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-five-projection-work-clocks-have-an-issue-clock
  (implies (equal (len work-pins) 5) (consp work-pins))
  :hints (("Goal" :cases ((consp work-pins)) :in-theory (enable len)))))

(local (defthmd s03-the-released-projection-entry-has-a-seven-bit-position
  (implies (s14-progress-domain (list 1 0 pc 0 i j k ell pos limit))
    (unsigned-byte-p 7 pos))
  :hints (("Goal"
           :expand ((s14-progress-domain (list 1 0 pc 0 i j k ell pos limit)))
           :in-theory (union-theories '(nth car-cons cdr-cons eql (:e zp) (:e binary-+))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-a-trained-projection-site-selects-a-released-fast-opcode
  (implies (and (s03-pre-head-projection-site-p pc) (unsigned-byte-p 7 pos))
    (and (natp pc) (< pc 98)
         (not (member-equal (car (s14-progress-decode pc pos)) '(2 9 11)))))
  :hints (("Goal"
           :use (s03-the-pre-head-controller-enables-the-narrow-engine-exactly-at-the-seven-projection-sites)
           :in-theory (union-theories '(s03-pre-head-projection-site-p member-equal (:e natp) (:e <)
                                        (:e unsigned-byte-p))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defthm stories260k-fit03-the-completed-trained-projection-preserves-the-sampled-memory-invariant
  (b* ((common (s260-source-configuration))
       (rom (acl2::stories260k-fixed-rom))
       ((mv fetched fetch &) (s03-work-edge (s03-source-edge-environment prior fetch-pin common)))
       ((mv waited wait &) (s03-work-edge (s03-source-edge-environment fetched wait-pin common)))
       (held (s03-service-state-after-pins work-pins waited common))
       ((mv next retirement &) (s03-work-edge (s03-source-edge-environment held retire-pin common)))
       (entry (list 1 0 pc 0 i j k ell pos limit))
       (before-store (s03-pre-head-source-and-reference-after-pins
                       (list* fetch-pin wait-pin work-pins) prior rom sampled greedy shadow dirty 0))
       (sampled-before (cadr before-store))
       (greedy-before (caddr before-store))
       ((mv sampled-next & &) (acl2::ts-core-clock rom sampled-before))
       ((mv greedy-next & &) (acl2::tp-engine rom greedy-before))
       (cache (acl2::m5d-cache-shadow-step rom greedy-before (cadddr before-store) (nth 4 before-store)))
       (marks-next (acl2::s03-reference-clock-scratch-marks rom sampled-before marks)))
    (implies (and (s03-pre-head-projection-site-p pc)
                  (s03-sampled-pre-head-memory-matches-p prior rom sampled greedy tail shadow dirty marks)
                  (s03-all-marked-scalars-agree-p prior (acl2::tp-get :ram sampled) marks)
                  (equal (s03-pre-head-saved-cursor prior) entry) (consp (acl2::tp-get :plan sampled))
                  (equal (car fetch-pin) 1) (equal (s03-head-contact "cancel" fetch) 0)
                  (equal (car wait-pin) 1) (equal (s03-head-contact "cancel" wait) 0)
                  (equal (len work-pins) 5) (s03-released-uncancelled-core-pin-prefix-p work-pins waited common)
                  (equal (car retire-pin) 1) (equal (s03-head-contact "cancel" retirement) 0))
      (and (s03-sampled-pre-head-memory-matches-p next rom sampled-next greedy-next tail
               (car cache) (cadr cache) marks-next)
           (s03-all-marked-scalars-agree-p next (acl2::tp-get :ram sampled-next) marks-next))))
  :hints (("Goal"
           :use (s03-the-released-projection-entry-has-a-seven-bit-position
                 s03-a-trained-projection-site-selects-a-released-fast-opcode
                 s03-five-projection-work-clocks-have-an-issue-clock
                 stories260k-fit03-a-released-trained-projection-retires-its-exact-sampled-reference-value
                 (:instance s03-a-correct-fast-slot-after-fetch-and-wait-preserves-the-sampled-memory-invariant
                            (rom (acl2::stories260k-fixed-rom))))
           :in-theory (union-theories '(s03-sampled-pre-head-memory-matches-p s03-sampled-source-cursor-aligned-p
                                        (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))
  :rule-classes nil)
