(in-package "ACL2")
(include-book "reference-sampled-normalization-ready-activation"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "reference-pre-head-scratch-clocks"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/append" :dir :system))
(local (include-book "std/lists/take" :dir :system))
(local (include-book "std/lists/nthcdr" :dir :system))

(local (defthmd s03-the-fitted-final-cursor-has-the-full-head-plan-at-zero-index
  (equal (m5d-logical-cursor (list 1 0 90 0 0 0 0 0 pos pos))
         (list (tp-head pos) 0 0))
  :hints (("Goal"
           :in-theory (e/d (m5d-logical-cursor m5d-flat-index m5d-remaining-plan
                            m5d-after-region m5d-local-blocks m5d-region-blocks
                            m5d-source-region m5d-source-block m5d-within-block m5d-body-width)
                           (tp-head tp-layer m5d-prefix-blocks))
           :do-not-induct t))))

(local (defthmd s03-the-full-reference-head-count-and-first-two-blocks
  (and (equal (len (tp-head pos)) 8)
       (equal (take 2 (tp-head pos))
              (list (tp-block nil '((:copy (:ss) 0)) 0 pos)
                    (s03-final-square-reference-block pos))))
  :hints (("Goal"
           :in-theory (e/d (tp-head tp-rms tp-block s03-final-square-reference-block take len)
                           (tp-layer))
           :do-not-induct t))))

(local (defthm s03-dropping-the-two-selection-blocks-keeps-the-sampled-normalization-prefix
  (implies (and (equal (len tail) 2)
                (equal (append plan tail) (tp-head pos)))
    (equal plan
           (list* (tp-block nil '((:copy (:ss) 0)) 0 pos)
                  (s03-final-square-reference-block pos) (nthcdr 2 plan))))
  :hints (("Goal"
           :use (s03-the-full-reference-head-count-and-first-two-blocks
                 (:instance append-of-take-and-nthcdr (n 2) (x plan))
                 (:instance take-of-append (n 2) (x plan) (y tail)))
           :in-theory (e/d (append len)
                           (tp-head take take-of-append append-of-take-and-nthcdr
                            tp-block s03-final-square-reference-block))
           :do-not-induct t))
  :rule-classes nil))

(defthmd stories260k-fit03-the-aligned-sampled-normalization-entry-has-every-activation-mark
  (implies (and (s03-reference-core-matches-p sampled greedy tail)
                (equal (len tail) 2)
                (equal (m5d-reference-cursor greedy)
                       (m5d-logical-cursor (list 1 0 90 0 0 0 0 0 pos pos)))
                (s03-scratch-state-ready-p sampled marks)
                (unsigned-byte-p 6 lane))
    (s14-word-defined (list :x lane) marks))
  :hints (("Goal"
           :use (s03-the-fitted-final-cursor-has-the-full-head-plan-at-zero-index
                 (:instance s03-dropping-the-two-selection-blocks-keeps-the-sampled-normalization-prefix
                            (plan (tp-get :plan sampled)))
                 (:instance stories260k-fit03-a-ready-plan-starting-with-final-normalization-requires-every-activation-mark
                            (rest (nthcdr 2 (tp-get :plan sampled)))))
           :in-theory (union-theories '(s03-reference-core-matches-p s03-reference-core-data
                                        m5d-reference-cursor s03-scratch-state-ready-p
                                        car-cons cdr-cons cons-equal (:e nfix) (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t)))
