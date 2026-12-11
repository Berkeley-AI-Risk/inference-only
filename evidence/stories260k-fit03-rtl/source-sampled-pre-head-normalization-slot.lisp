(in-package "SV")
(include-book "source-sampled-pre-head-reference-slot-guard"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-slot-cursor"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-reference-slot-prefix"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-complete-slot-scan"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reference-sampled-slot-pin-shape"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "reference-sampled-normalization-slot-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/append" :dir :system))

(local (defthmd s03-the-saved-position-is-cursor-word-eight
  (equal (nth 8 cursor) (car (cddddr (cddddr cursor))))
  :hints (("Goal" :in-theory (enable nth) :do-not-induct t))))

(local (defthmd s03-the-reference-slot-at-the-saved-intake-has-the-same-clock-length
  (b* (((list prior & & sampled) frame)
       (rom (acl2::stories260k-fixed-rom))
       (txn (acl2::s03-sampled-decoded-transaction rom sampled)))
    (implies (s03-related-pre-head-slot-entry-p frame tail marks)
      (and (equal (acl2::tp-get :age sampled) 0)
           (equal (acl2::tp-slot (car txn)) (s03-saved-pre-head-slot-length prior)))))
  :hints (("Goal"
           :use (s03-a-related-slot-entry-cursor-is-recovered-from-its-ten-words
                 (:instance s03-a-related-age-zero-cursor-determines-the-reference-slot-length
                            (pc (caddr (s03-pre-head-saved-cursor (car frame))))
                            (i (nth 4 (s03-pre-head-saved-cursor (car frame))))
                            (j (nth 5 (s03-pre-head-saved-cursor (car frame))))
                            (k (nth 6 (s03-pre-head-saved-cursor (car frame))))
                            (ell (nth 7 (s03-pre-head-saved-cursor (car frame))))
                            (pos (nth 8 (s03-pre-head-saved-cursor (car frame))))
                            (limit (nth 9 (s03-pre-head-saved-cursor (car frame))))))
           :in-theory (union-theories '(s03-related-pre-head-slot-entry-p s03-saved-pre-head-slot-length
                                        s03-the-saved-position-is-cursor-word-eight (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(local (defthmd s03-a-slot-before-the-final-two-blocks-has-a-live-prefix-instruction
  (b* ((sampled (cadddr frame))
       (plan (acl2::tp-get :plan sampled)))
    (implies (and (s03-related-pre-head-slot-entry-p frame tail marks)
                  (equal plan (append prefix untouched)) (equal (len untouched) 2))
      (and (consp prefix)
           (< (nfix (acl2::tp-get :index sampled)) (acl2::tp-count (car prefix))))))
  :hints (("Goal"
           :use s03-a-related-pre-head-slot-enters-the-reference-with-a-live-instruction-before-the-logit-plan
           :in-theory (union-theories '(binary-append acl2::car-of-append car-cons cdr-cons (:e equal) (:e <))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(make-event
  (b* ((rom '(acl2::stories260k-fixed-rom))
       (edge '(cadr frame)) (ref '(cadddr frame)) (prior '(car frame))
       (count `(s03-saved-pre-head-slot-length ,prior))
       (hold '(take (- (len pins) 4) (cdddr pins)))
       (before `(append (list (car pins) (cadr pins) (caddr pins)) ,hold))
       (retire '(car (nthcdr (- (len pins) 4) (cdddr pins))))
       (checked `(acl2::s03-reference-prefix-history pins ,edge ,rom ,ref prefix untouched))
       (next `(cadddr (s03-sampled-hold-frame-after-pins pins frame)))
       (base `((s03-related-pre-head-slot-entry-p frame tail marks)
               (equal (acl2::tp-get :plan ,ref) (append prefix untouched)) (equal (len untouched) 2)
               (true-listp pins) (equal (len pins) ,count)
               (acl2::s03-reference-service-prefix-is-released-and-uncancelled-p pins ,edge ,rom ,ref))))
    `(progn
       (local (defthmd s03-a-complete-slot-validates-its-reference-normalization-history
         (implies (and ,@base) (car ,checked))
         :hints (("Goal"
                  :use (s03-a-slot-before-the-final-two-blocks-has-a-live-prefix-instruction
                        s03-a-related-pre-head-slot-enters-the-reference-with-a-live-instruction-before-the-logit-plan
                        s03-the-reference-slot-at-the-saved-intake-has-the-same-clock-length
                        (:instance acl2::s03-a-complete-pin-slot-splits-at-the-three-intake-clocks-and-final-retirement
                                   (acl2::pins pins))
                        (:instance acl2::s03-a-released-reference-slot-validates-its-actual-remaining-normalization-prefix
                                   (acl2::before ,before) (acl2::pin ,retire) (acl2::edge ,edge)
                                   (acl2::rom ,rom) (acl2::engine ,ref) (acl2::prefix prefix) (acl2::untouched untouched)))
                  :in-theory (e/d (s03-related-pre-head-slot-entry-p s03-working-hold-command-frame-p
                                   s03-saved-pre-head-slot-length)
                                  (s03-pre-head-saved-cursor s14-progress-decode
                                   acl2::s03-reference-prefix-history acl2::s03-reference-prefix-after-clock
                                   acl2::s03-sampled-reference-after-pins acl2::s03-sampled-decoded-transaction
                                   acl2::s03-reference-service-prefix-is-released-and-uncancelled-p
                                   acl2::tp-get acl2::tp-slot acl2::stories260k-fixed-rom take nthcdr
                                   s03-matched-pre-issue-intake-frame-p))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (defthmd stories260k-fit03-a-complete-released-arithmetic-slot-validates-the-remaining-normalization-history
         (implies (and ,@base)
           (and (car ,checked)
                (equal (acl2::tp-get :plan ,next) (append (cdr ,checked) untouched))))
         :hints (("Goal"
                  :use (s03-a-complete-slot-validates-its-reference-normalization-history
                        (:instance acl2::s03-the-actual-released-prefix-history-keeps-the-completed-prefix-memory
                                   (acl2::pins pins) (acl2::edge ,edge) (acl2::rom ,rom) (acl2::engine ,ref)
                                   (acl2::prefix prefix) (acl2::untouched untouched))
                        s03-the-released-hold-frame-finishes-at-the-configured-rtl-and-sampled-service-states)
                  :in-theory (union-theories '(s03-related-pre-head-slot-entry-p s03-working-hold-command-frame-p
                                               (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))))
