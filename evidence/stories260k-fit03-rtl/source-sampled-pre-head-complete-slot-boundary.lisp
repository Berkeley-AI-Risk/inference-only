(in-package "SV")
(include-book "source-sampled-pre-head-released-retirement"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-complete-slot-scan"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(include-book "source-sampled-pre-head-slot-cursor"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(make-event
  (b* ((rom '(acl2::stories260k-fixed-rom))
       (frame '(list prior edge ghost sampled greedy shadow dirty tx-cursor))
       (count '(s03-saved-pre-head-slot-length prior))
       (start '(list 1 0 pc 0 i j k ell pos limit))
       (end-of-hold '(cdddr pins))
       (hold-count '(- (len pins) 4))
       (hold `(take ,hold-count ,end-of-hold))
       (retire `(car (nthcdr ,hold-count ,end-of-hold)))
       (next `(s03-sampled-hold-frame-after-pins pins ,frame))
       (marked `(s03-released-core-history-marks pins ,frame marks))
       (base `((s03-related-pre-head-slot-entry-p ,frame tail marks)
               (equal (s03-pre-head-saved-cursor prior) ,start)
               (true-listp pins) (equal (len pins) ,count) (acl2::tp-pins-p pins)
               (acl2::s03-reference-service-prefix-is-released-and-uncancelled-p pins edge ,rom sampled))))
    `(local (defthmd s03-a-complete-released-slot-list-establishes-its-retirement-boundary
       (implies (and ,@base)
         (and (s03-source-and-reference-clocks-agree-p pins prior edge ghost ,rom sampled)
              (car ,marked)
              (equal (acl2::tp-get :tape (cadddr ,next)) (acl2::tp-get :tape sampled))
              (if (< (caddr (s03-pre-head-saved-cursor (car ,next))) 98)
                  (s03-related-pre-head-slot-entry-p ,next tail (cdr ,marked))
                (s03-sampled-pc98-handoff-ready-p ,next limit tail (cdr ,marked)))))
       :hints (("Goal"
                :use ((:instance acl2::s03-a-complete-pin-slot-splits-at-the-three-intake-clocks-and-final-retirement
                                 (acl2::pins pins))
                      (:instance stories260k-fit03-a-complete-released-slot-establishes-the-next-slot-or-the-normalized-head
                                 (fetch-pin (car pins)) (wait-pin (cadr pins)) (issue-pin (caddr pins))
                                 (hold-pins ,hold) (retire-pin ,retire)))
                :in-theory (union-theories '(s03-saved-pre-head-slot-length car-cons cdr-cons
                                             (:e binary-+) (:e unary--) (:e <) (:e equal))
                                           (theory 'minimal-theory))
                :do-not '(preprocess)
                :do-not-induct t))))))

(defthmd stories260k-fit03-a-complete-released-pin-list-matches-and-yields-the-next-slot-or-exact-head-entry
  (b* (((list prior edge ghost sampled) frame)
       (rom (acl2::stories260k-fixed-rom))
       (next (s03-sampled-hold-frame-after-pins pins frame))
       (marked (s03-released-core-history-marks pins frame marks))
       (limit (nth 9 (s03-pre-head-saved-cursor prior))))
    (implies (and (s03-related-pre-head-slot-entry-p frame tail marks)
                  (true-listp pins) (equal (len pins) (s03-saved-pre-head-slot-length prior))
                  (acl2::tp-pins-p pins)
                  (acl2::s03-reference-service-prefix-is-released-and-uncancelled-p pins edge rom sampled))
      (and (s03-source-and-reference-clocks-agree-p pins prior edge ghost rom sampled)
           (car marked)
           (equal (acl2::tp-get :tape (cadddr next)) (acl2::tp-get :tape sampled))
           (if (< (caddr (s03-pre-head-saved-cursor (car next))) 98)
               (s03-related-pre-head-slot-entry-p next tail (cdr marked))
             (s03-sampled-pc98-handoff-ready-p next limit tail (cdr marked))))))
  :hints (("Goal"
           :use (s03-a-related-slot-entry-cursor-is-recovered-from-its-ten-words
                 (:instance s03-a-complete-released-slot-list-establishes-its-retirement-boundary
                            (prior (car frame)) (edge (cadr frame)) (ghost (caddr frame)) (sampled (cadddr frame))
                            (greedy (car (cddddr frame))) (shadow (cadr (cddddr frame)))
                            (dirty (caddr (cddddr frame))) (tx-cursor (cadddr (cddddr frame)))
                            (pc (caddr (s03-pre-head-saved-cursor (car frame))))
                            (i (nth 4 (s03-pre-head-saved-cursor (car frame))))
                            (j (nth 5 (s03-pre-head-saved-cursor (car frame))))
                            (k (nth 6 (s03-pre-head-saved-cursor (car frame))))
                            (ell (nth 7 (s03-pre-head-saved-cursor (car frame))))
                            (pos (nth 8 (s03-pre-head-saved-cursor (car frame))))
                            (limit (nth 9 (s03-pre-head-saved-cursor (car frame))))))
           :in-theory (union-theories '(s03-related-pre-head-slot-entry-p s03-arithmetic-frame-fields-p
                                        car-cons cdr-cons (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
