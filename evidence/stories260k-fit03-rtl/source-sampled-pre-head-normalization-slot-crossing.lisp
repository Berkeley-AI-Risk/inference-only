(in-package "SV")
(include-book "source-sampled-pre-head-normalization-boundary-clock"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-iterative-slot-arguments"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-slot-cursor"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-complete-slot-scan"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reference-sampled-slot-pin-shape"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthmd s03-the-normalization-retirement-singleton-is-released-and-uncancelled
  (implies (acl2::s03-reference-service-prefix-is-released-and-uncancelled-p (list pin) edge rom reference)
    (and (equal (car pin) 1) (not (acl2::s03-sampled-reference-receives-clear-p reference))))
  :hints (("Goal"
           :in-theory (union-theories '(acl2::s03-reference-service-prefix-is-released-and-uncancelled-p
                                        endp car-cons cdr-cons)
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-the-arithmetic-history-with-one-final-pin-ends-at-its-step
  (equal (s03-sampled-hold-frame-after-pins (append prefix (list pin)) frame)
         (s03-sampled-hold-frame-step
          pin (s03-sampled-hold-frame-after-pins prefix frame)))
  :hints (("Goal"
           :use ((:instance s03-the-threaded-arithmetic-frame-composes-over-consecutive-physical-pins
                            (suffix (list pin))))
           :expand ((s03-sampled-hold-frame-after-pins
                     (list pin) (s03-sampled-hold-frame-after-pins prefix frame))
                    (:free (after) (s03-sampled-hold-frame-after-pins nil after)))
           :in-theory (union-theories '(endp car-cons cdr-cons) (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(local (defthmd s03-a-complete-arithmetic-slot-has-the-explicit-final-frame-step
  (equal (s03-sampled-hold-frame-after-pins (list* fetch wait issue (append hold (list retire))) frame)
         (s03-sampled-hold-frame-step
          retire (s03-sampled-hold-frame-after-pins (list* fetch wait issue hold) frame)))
  :hints (("Goal"
           :use ((:instance s03-the-arithmetic-history-with-one-final-pin-ends-at-its-step
                            (prefix (list* fetch wait issue hold)) (pin retire)))
           :in-theory (union-theories '(binary-append car-cons cdr-cons endp) (theory 'minimal-theory))
           :do-not-induct t))))

(make-event
  (b* ((rom '(acl2::stories260k-fixed-rom))
       (frame '(list prior edge ghost sampled greedy shadow dirty tx-cursor))
       (before '(append (list fetch-pin wait-pin issue-pin) hold-pins))
       (pins `(append ,before (list retire-pin)))
       (terminal `(s03-sampled-hold-frame-after-pins ,before ,frame))
       (ref `(cadddr ,terminal))
       (next `(s03-sampled-hold-frame-after-pins ,pins ,frame))
       (code '(car (s14-progress-decode pc pos)))
       (iterative `(member-equal ,code '(9 11)))
       (first '(list 1 0 pc 0 i j k ell pos limit))
       (age '(+ 3 (len hold-pins)))
       (idle `(s03-iterative-engine-saved (if (equal ,code 11) :root :divider) prior))
       (base `((s03-matched-pre-issue-intake-frame-p ,frame ,first tail marks)
               (s03-working-hold-command-frame-p ,frame) (s03-saved-exponential-response-is-safe-p prior)
               (acl2::m5dp-token-list-p (acl2::tp-get :tape sampled))
               (true-listp hold-pins) (equal (len hold-pins) (if ,iterative 124 4))
               (acl2::tp-pins-p ,pins)
               (acl2::s03-reference-service-prefix-is-released-and-uncancelled-p ,pins edge ,rom sampled)))
       (split `((acl2::tp-pins-p ,before)
                (acl2::s03-reference-service-prefix-is-released-and-uncancelled-p ,before edge ,rom sampled)
                (equal (car retire-pin) 1) (bitp (cadr retire-pin))
                (not (acl2::s03-sampled-reference-receives-clear-p ,ref)))))
    `(progn
       (local (defthmd s03-the-slot-before-normalization-splits-its-released-prefix-and-terminal-pin
         (implies (and ,@base) (and ,@split))
         :hints (("Goal"
                  :use ((:instance acl2::s03-splitting-a-binary-history-at-a-true-prefix-preserves-binary-pins-on-both-sides
                                   (acl2::prefix ,before) (acl2::suffix (list retire-pin)))
                        (:instance s03-reference-release-and-clear-checks-compose-at-an-exact-arithmetic-boundary
                                   (frame ,frame) (prefix ,before) (suffix (list retire-pin)))
                        (:instance s03-the-normalization-retirement-singleton-is-released-and-uncancelled
                                   (pin retire-pin) (edge (cadr ,terminal)) (rom ,rom) (reference ,ref)))
                  :expand ((acl2::tp-pins-p (list retire-pin)))
                  :in-theory (union-theories '(s03-working-hold-command-frame-p
                                               endp true-listp binary-append car-cons cdr-cons
                                               (:e len) (:e bitp) (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (defthmd stories260k-fit03-a-released-arithmetic-slot-before-pc90-cannot-skip-the-normalization-boundary
         (implies (and ,@base (< pc 90))
           (<= (caddr (s03-pre-head-saved-cursor (car ,next))) 90))
         :hints (("Goal"
                  :use (s03-the-slot-before-normalization-splits-its-released-prefix-and-terminal-pin
                        stories260k-fit03-a-related-instruction-matches-every-released-clock-from-intake-to-the-retirement-boundary
                        stories260k-fit03-a-related-iterative-prefix-establishes-the-retiring-tape-and-signed-divider-argument
                        (:instance stories260k-fit03-the-related-pre-head-prefix-keeps-the-exact-tape-and-transaction-before-retirement
                                   (frame ,frame) (pins ,before))
                        (:instance stories260k-fit03-a-related-released-retirement-cannot-skip-the-final-normalization-entry
                                   (frame ,terminal) (pin retire-pin) (age ,age) (idle ,idle)))
                  :in-theory (union-theories '(s03-working-hold-command-frame-p len binary-append endp
                                               s03-the-arithmetic-history-with-one-final-pin-ends-at-its-step
                                               s03-a-complete-arithmetic-slot-has-the-explicit-final-frame-step
                                               member-equal car-cons cdr-cons (:e binary-+) (:e <) (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))))

(make-event
  (b* ((rom '(acl2::stories260k-fixed-rom))
       (source '(car frame))
       (cursor `(s03-pre-head-saved-cursor ,source))
       (hold '(take (- (len pins) 4) (cdddr pins)))
       (retire '(car (nthcdr (- (len pins) 4) (cdddr pins))))
       (frame-fields `((prior ,source) (edge (cadr frame)) (ghost (caddr frame)) (sampled (cadddr frame))
                       (greedy (car (cddddr frame))) (shadow (cadr (cddddr frame)))
                       (dirty (caddr (cddddr frame))) (tx-cursor (cadddr (cddddr frame)))))
       (coordinates `((pc (caddr ,cursor)) (i (nth 4 ,cursor)) (j (nth 5 ,cursor)) (k (nth 6 ,cursor))
                      (ell (nth 7 ,cursor)) (pos (nth 8 ,cursor)) (limit (nth 9 ,cursor)))))
    `(defthmd stories260k-fit03-a-complete-released-pin-slot-before-pc90-reaches-at-most-the-normalization-entry
       (implies (and (s03-related-pre-head-slot-entry-p frame tail marks)
                     (< (caddr ,cursor) 90)
                     (true-listp pins) (equal (len pins) (s03-saved-pre-head-slot-length ,source))
                     (acl2::tp-pins-p pins)
                     (acl2::s03-reference-service-prefix-is-released-and-uncancelled-p pins (cadr frame) ,rom (cadddr frame)))
         (<= (caddr (s03-pre-head-saved-cursor (car (s03-sampled-hold-frame-after-pins pins frame)))) 90))
       :hints (("Goal"
                :use (s03-a-related-slot-entry-cursor-is-recovered-from-its-ten-words
                      (:instance acl2::s03-a-complete-pin-slot-splits-at-the-three-intake-clocks-and-final-retirement
                                 (acl2::pins pins))
                      (:instance stories260k-fit03-a-released-arithmetic-slot-before-pc90-cannot-skip-the-normalization-boundary
                                 ,@frame-fields ,@coordinates
                                 (fetch-pin (car pins)) (wait-pin (cadr pins)) (issue-pin (caddr pins))
                                 (hold-pins ,hold) (retire-pin ,retire)))
                :in-theory (union-theories '(s03-related-pre-head-slot-entry-p s03-arithmetic-frame-fields-p
                                             s03-saved-pre-head-slot-length nth car-cons cdr-cons
                                             (:e zp) (:e binary-+) (:e unary--) (:e <) (:e equal))
                                           (theory 'minimal-theory))
                :do-not '(preprocess)
                :do-not-induct t)))))
