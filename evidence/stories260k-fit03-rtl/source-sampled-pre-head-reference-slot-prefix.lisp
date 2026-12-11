(in-package "SV")
(include-book "source-sampled-pre-head-intake-command"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-reference-instruction"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthmd s03-a-natural-physical-pin-count-does-not-need-numeric-fixing
  (equal (fix (len pins)) (len pins))
  :hints (("Goal" :in-theory (enable fix)))))

(defthmd s03-the-threaded-arithmetic-prefix-counts-the-actual-number-of-clocks
  (implies (natp (cadr frame))
    (equal (cadr (s03-sampled-hold-frame-after-pins pins frame))
           (+ (len pins) (cadr frame))))
  :hints (("Goal"
           :induct (s03-sampled-hold-frame-after-pins pins frame)
           :in-theory (e/d (s03-sampled-hold-frame-after-pins s03-the-first-four-hold-frame-fields-are-the-paired-observer-step
                            len natp nfix)
                           (s03-sampled-hold-frame-step s03-observe-sampled-source-edge acl2::ts-cycle)))))

(defthmd s03-a-related-age-zero-cursor-determines-the-reference-slot-length
  (b* ((rom (acl2::stories260k-fixed-rom))
       ((list & & & reference) frame)
       (cursor (list 1 0 pc 0 i j k ell pos limit))
       (code (car (s14-progress-decode pc pos)))
       (tx (acl2::s03-sampled-decoded-transaction rom reference)))
    (implies (s03-matched-pre-issue-intake-frame-p frame cursor tail marks)
      (and (equal (acl2::tp-get :age reference) 0)
           (acl2::s03-sampled-latched-transaction-matches-p rom reference)
           (equal (acl2::tp-slot (car tx)) (if (member-equal code '(9 11)) 128 8)))))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-the-sampled-reference-active-instruction-and-clock-match-the-pre-head-access-table
                            (prior (car frame)) (sampled (cadddr frame)) (age 0) (rom (acl2::stories260k-fixed-rom))
                            (greedy (car (cddddr frame))) (shadow (cadr (cddddr frame))) (dirty (caddr (cddddr frame)))))
           :in-theory (union-theories '(s03-matched-pre-issue-intake-frame-p s03-sampled-pre-head-memory-matches-p
                                        acl2::s03-sampled-decoded-transaction acl2::tp-transaction car-cons cdr-cons
                                        (:e nth) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))

(defthmd stories260k-fit03-the-related-pre-head-prefix-keeps-the-exact-tape-and-transaction-before-retirement
  (b* ((rom (acl2::stories260k-fixed-rom))
       ((list & edge & reference) frame)
       (cursor (list 1 0 pc 0 i j k ell pos limit))
       (code (car (s14-progress-decode pc pos)))
       (next (cadddr (s03-sampled-hold-frame-after-pins pins frame))))
    (implies (and (s03-matched-pre-issue-intake-frame-p frame cursor tail marks)
                  (natp edge)
                  (<= (len pins) (if (member-equal code '(9 11)) 127 7))
                  (acl2::s03-reference-service-prefix-is-released-and-uncancelled-p pins edge rom reference))
      (and (equal (acl2::tp-get :tape next) (acl2::tp-get :tape reference))
           (equal (acl2::s03-sampled-decoded-transaction rom next)
                  (acl2::s03-sampled-decoded-transaction rom reference))
           (equal (acl2::tp-get :age next) (len pins)))))
  :hints (("Goal"
           :use (s03-a-natural-physical-pin-count-does-not-need-numeric-fixing
                 s03-a-related-age-zero-cursor-determines-the-reference-slot-length
                 s03-the-released-hold-frame-finishes-at-the-configured-rtl-and-sampled-service-states
                 (:instance acl2::s03-a-released-reference-prefix-keeps-its-active-transaction-until-the-retirement-clock
                            (acl2::pins pins) (acl2::edge (cadr frame))
                            (acl2::rom (acl2::stories260k-fixed-rom)) (acl2::s (cadddr frame))))
           :in-theory (union-theories '(s03-matched-pre-issue-intake-frame-p acl2::unicity-of-0
                                        (:type-prescription len) (:e natp) (:e binary-+) (:e unary--) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
