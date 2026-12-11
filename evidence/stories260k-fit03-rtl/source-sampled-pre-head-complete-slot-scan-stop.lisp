(in-package "SV")
(include-book "source-sampled-pre-head-complete-slot-scan-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reference-sampled-slot-pin-shape"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(defthmd s03-a-complete-slot-scan-stopping-before-its-target-has-no-complete-released-slot-left
  (b* (((mv & rest final-frame &) (s03-scan-complete-released-pre-head-slots pins frame marks target))
       ((list prior edge & reference) final-frame)
       (count (s03-saved-pre-head-slot-length prior))
       ((mv partial &) (acl2::s03-split-released-slot-pins count rest edge (acl2::stories260k-fixed-rom) reference)))
    (implies (< (caddr (s03-pre-head-saved-cursor prior)) target)
      (not (equal (len partial) count))))
  :hints (("Goal"
           :induct (s03-scan-complete-released-pre-head-slots pins frame marks target)
           :in-theory (union-theories '(s03-scan-complete-released-pre-head-slots mv-nth
                                        car-cons cdr-cons (:e equal))
                                      (theory 'minimal-theory)))))

(make-event
  (b* ((rom '(acl2::stories260k-fixed-rom))
       (scan '(s03-scan-complete-released-pre-head-slots pins frame marks target))
       (used `(mv-nth 0 ,scan)) (rest `(mv-nth 1 ,scan))
       (final-frame `(mv-nth 2 ,scan))
       (prior `(car ,final-frame)) (edge `(cadr ,final-frame)) (reference `(cadddr ,final-frame))
       (count `(s03-saved-pre-head-slot-length ,prior))
       (split `(acl2::s03-split-released-slot-pins ,count ,rest ,edge ,rom ,reference))
       (partial `(mv-nth 0 ,split)) (interrupted `(mv-nth 1 ,split))
       (at-interrupt `(acl2::s03-sampled-reference-after-pins ,partial ,edge ,rom ,reference)))
    `(defthmd s03-a-complete-slot-scan-stopping-before-its-target-leaves-a-short-released-prefix
       (implies (and (acl2::tp-pins-p pins)
                     (< (caddr (s03-pre-head-saved-cursor ,prior)) target))
         (and (acl2::tp-pins-p ,used)
              (true-listp ,partial) (acl2::tp-pins-p ,partial) (acl2::tp-pins-p ,interrupted)
              (equal (append ,partial ,interrupted) ,rest)
              (< (len ,partial) ,count)
              (acl2::s03-reference-service-prefix-is-released-and-uncancelled-p ,partial ,edge ,rom ,reference)
              (implies (consp ,interrupted)
                (or (equal (caar ,interrupted) 0)
                    (acl2::s03-sampled-reference-receives-clear-p ,at-interrupt)))))
       :hints (("Goal"
                :use (s03-a-complete-slot-scan-stopping-before-its-target-has-no-complete-released-slot-left
                      s03-scanning-complete-released-slots-reconstructs-the-actual-history-and-frame
                      (:instance acl2::s03-the-released-slot-split-reconstructs-the-original-pins-at-the-exact-boundary
                                 (acl2::count ,count) (acl2::pins ,rest) (acl2::edge ,edge)
                                 (acl2::rom ,rom) (acl2::s ,reference))
                      (:instance acl2::s03-splitting-a-binary-history-at-a-true-prefix-preserves-binary-pins-on-both-sides
                                 (acl2::prefix ,used) (acl2::suffix ,rest))
                      (:instance acl2::s03-splitting-a-binary-history-at-a-true-prefix-preserves-binary-pins-on-both-sides
                                 (acl2::prefix ,partial) (acl2::suffix ,interrupted)))
                :in-theory (union-theories '(s03-saved-pre-head-slot-length acl2::tp-pins-p bitp nfix
                                             (:e equal) (:e <))
                                           (theory 'minimal-theory))
                :do-not '(preprocess)
                :do-not-induct t)))))
