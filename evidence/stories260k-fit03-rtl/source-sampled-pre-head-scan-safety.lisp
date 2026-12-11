(in-package "SV")
(include-book "source-sampled-pre-head-complete-history-refinement"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-slot-cursor"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reference-sampled-binary-phase-split"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(make-event
  (b* ((rom '(acl2::stories260k-fixed-rom))
       (prior '(car frame)) (edge '(cadr frame)) (ref '(cadddr frame))
       (cursor `(s03-pre-head-saved-cursor ,prior))
       (count `(s03-saved-pre-head-slot-length ,prior))
       (after `(s03-sampled-hold-frame-after-pins pins frame))
       (coordinates `((pc (caddr ,cursor)) (i (nth 4 ,cursor)) (j (nth 5 ,cursor))
                      (k (nth 6 ,cursor)) (ell (nth 7 ,cursor)) (pos (nth 8 ,cursor)) (limit (nth 9 ,cursor))))
       (hold '(take (- (len pins) 4) (cdddr pins)))
       (retire '(car (nthcdr (- (len pins) 4) (cdddr pins))))
       (split `(acl2::s03-split-released-slot-pins ,count pins ,edge ,rom ,ref))
       (slot `(mv-nth 0 ,split))
       (final '(mv-nth 2 (s03-scan-complete-released-pre-head-slots pins frame marks target))))
    `(progn
       (local (defthmd s03-one-complete-related-arithmetic-slot-keeps-the-tape-and-exponential-safety-at-retirement
         (implies (and (s03-related-pre-head-slot-entry-p frame tail marks)
                       (true-listp pins) (equal (len pins) ,count) (acl2::tp-pins-p pins)
                       (acl2::s03-reference-service-prefix-is-released-and-uncancelled-p pins ,edge ,rom ,ref))
           (and (s03-saved-exponential-response-is-safe-p (car ,after))
                (equal (acl2::tp-get :tape (cadddr ,after)) (acl2::tp-get :tape ,ref))))
         :hints (("Goal"
                  :use (s03-a-related-slot-entry-cursor-is-recovered-from-its-ten-words
                        stories260k-fit03-a-complete-released-pin-list-matches-and-yields-the-next-slot-or-exact-head-entry
                        (:instance acl2::s03-a-complete-pin-slot-splits-at-the-three-intake-clocks-and-final-retirement
                                   (acl2::pins pins))
                        (:instance stories260k-fit03-a-released-arithmetic-slot-retires-with-a-safe-exponential-response
                                   (prior ,prior) (edge ,edge) (ghost (caddr frame)) (sampled ,ref)
                                   (greedy (car (cddddr frame))) (shadow (cadr (cddddr frame)))
                                   (dirty (caddr (cddddr frame))) (tx-cursor (cadddr (cddddr frame)))
                                   ,@coordinates
                                   (fetch-pin (car pins)) (wait-pin (cadr pins)) (issue-pin (caddr pins))
                                   (hold-pins ,hold) (retire-pin ,retire)))
                  :in-theory (union-theories '(s03-related-pre-head-slot-entry-p s03-arithmetic-frame-fields-p
                                               s03-saved-pre-head-slot-length car-cons cdr-cons
                                               (:e binary-+) (:e unary--) (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (local (defthmd s03-the-first-arithmetic-scan-slot-keeps-the-tape-and-exponential-safety
         (implies (and (s03-related-pre-head-retirement-boundary-p frame tail marks)
                       (acl2::tp-pins-p pins) (<= target 98) (< (caddr ,cursor) target) (equal (len ,slot) ,count))
           (and (s03-saved-exponential-response-is-safe-p (car (s03-sampled-hold-frame-after-pins ,slot frame)))
                (equal (acl2::tp-get :tape (cadddr (s03-sampled-hold-frame-after-pins ,slot frame)))
                       (acl2::tp-get :tape ,ref))))
         :hints (("Goal"
                  :use ((:instance s03-one-complete-related-arithmetic-slot-keeps-the-tape-and-exponential-safety-at-retirement
                                   (pins ,slot))
                        (:instance acl2::s03-the-released-phase-split-of-a-binary-history-qualifies-both-parts-and-the-first-stop-pin
                                   (acl2::pins pins) (acl2::budget ,count) (acl2::edge ,edge)
                                   (acl2::rom ,rom) (acl2::reference ,ref)))
                  :in-theory (union-theories '(s03-related-pre-head-retirement-boundary-p s03-saved-pre-head-slot-length
                                               (:e nfix) (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (defthmd stories260k-fit03-the-actual-arithmetic-scan-keeps-the-tape-and-retires-with-a-safe-exponential-response
         (implies (and (s03-related-pre-head-retirement-boundary-p frame tail marks)
                       (s03-saved-exponential-response-is-safe-p ,prior)
                       (acl2::tp-pins-p pins) (<= target 98))
           (and (s03-saved-exponential-response-is-safe-p (car ,final))
                (equal (acl2::tp-get :tape (cadddr ,final)) (acl2::tp-get :tape ,ref))))
         :hints (("Goal"
                  :induct (s03-scan-complete-released-pre-head-slots pins frame marks target)
                  :in-theory (union-theories '(s03-scan-complete-released-pre-head-slots mv-nth
                                               car-cons cdr-cons (:e zp) (:e binary-+) (:e unary--) (:e equal))
                                             (theory 'minimal-theory)))
                 ("Subgoal *1/1"
                  :use (s03-the-first-arithmetic-scan-slot-keeps-the-tape-and-exponential-safety
                        s03-the-first-complete-released-slot-preserves-the-retirement-boundary-and-matches)
                  :do-not-induct t))))))
