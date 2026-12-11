(in-package "SV")
(include-book "source-sampled-pre-head-memory-clock"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-head-cursor-from-working-state"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-head-row-reference"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reference-sampled-head-clear-pin-state"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "reference-sampled-head-normalized-marks"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "std/lists/append" :dir :system))
(local (include-book "std/lists/len" :dir :system))
(local (include-book "std/lists/take" :dir :system))
(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthmd s03-the-pc98-logical-cursor-has-only-the-clear-and-logit-blocks-before-the-two-selection-blocks
  (b* ((cursor (list 1 0 98 0 0 0 0 0 pos pos)) (schedule (car (acl2::m5d-logical-cursor cursor))))
    (and (equal (acl2::m5d-logical-cursor cursor) (list schedule 0 0))
         (equal (len schedule) 4)
         (equal (take 2 schedule)
                (list (acl2::s03-reference-head-clear-block pos) (acl2::s03-reference-head-logit-block pos)))))
  :hints (("Goal"
           :in-theory (e/d (acl2::m5d-logical-cursor acl2::m5d-flat-index acl2::m5d-remaining-plan
                            acl2::m5d-after-region acl2::m5d-local-blocks acl2::m5d-region-blocks
                            acl2::m5d-source-region acl2::m5d-source-block acl2::m5d-within-block acl2::m5d-body-width
                            acl2::tp-head acl2::tp-rms acl2::tp-block acl2::s03-reference-head-clear-block
                            acl2::s03-reference-head-logit-block)
                           (acl2::tp-layer acl2::m5d-prefix-blocks))
           :do-not-induct t))))

(local (defthmd s03-two-selection-blocks-leave-exactly-the-two-logit-blocks-of-the-current-plan
  (implies (and (equal (len (append plan tail)) 4) (equal (len tail) 2)
                (true-listp plan))
    (equal (take 2 (append plan tail)) plan))
  :hints (("Goal" :in-theory (enable acl2::take-of-append) :do-not-induct t))))

(defthmd stories260k-fit03-the-related-pre-head-memory-at-pc98-selects-the-actual-reference-logit-clear-clock
  (b* ((rom (acl2::stories260k-fixed-rom))
       (cursor (list 1 0 98 0 0 0 0 0 pos pos)))
    (implies (and (equal (s03-pre-head-saved-cursor prior) cursor)
                  (s03-sampled-pre-head-memory-matches-p prior rom sampled greedy tail shadow dirty marks)
                  (equal (len tail) 2) (true-listp (acl2::tp-get :plan sampled))
                  (not (acl2::tp-get :tx sampled)))
      (and (acl2::s03-reference-logit-clear-pin-state-p rom pos sampled)
           (equal (acl2::tp-get :index sampled) 0) (equal (acl2::tp-get :age sampled) 0)
           (equal (s03-head-saved-cursor prior) '(1 98 0 0 0 0)))))
  :hints (("Goal"
           :use (s03-the-physical-head-cursor-is-the-six-clock-fields-of-the-saved-working-cursor
                 s03-the-pc98-logical-cursor-has-only-the-clear-and-logit-blocks-before-the-two-selection-blocks
                 (:instance s03-two-selection-blocks-leave-exactly-the-two-logit-blocks-of-the-current-plan
                            (plan (acl2::tp-get :plan sampled))))
           :in-theory (union-theories '(s03-sampled-pre-head-memory-matches-p s03-sampled-source-cursor-aligned-p
                                        acl2::s03-sampled-core-fresh-shadow-p acl2::s03-reference-core-matches-p acl2::s03-reference-core-data
                                        acl2::m5d-reference-cursor acl2::s03-reference-logit-clear-pin-state-p
                                        nth car-cons cdr-cons cons-equal (:e unsigned-byte-p) (:e zp) (:e binary-+) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))

(local (defthmd s03-the-marked-physical-normalization-word-uses-the-real-saved-n-bank
  (implies (and (unsigned-byte-p 6 lane) (acl2::s14-word-defined (list :n lane) marks)
                (s03-marked-ordinary-banks-agree-p prior ram marks))
    (equal (s03-physical-final-normalization-word lane prior)
           (loghead 16 (acl2::tp-read (list :n lane) ram rom tape))))
  :hints (("Goal"
           :use ((:instance s03-marked-ordinary-banks-agree-p-necc (saved prior) (bank-address (cons :n lane))))
           :in-theory (union-theories '(s03-marked-ordinary-scratch-word-agrees-p
                                        s03-ordinary-reference-address-from-flat s03-saved-ordinary-scratch-word
                                        s03-physical-final-normalization-word acl2::tp-read unsigned-byte-p integer-range-p natp
                                        car-cons cdr-cons (:e member-eq) (:e s03-ordinary-reference-bank-row)
                                        (:e consp) (:e equal) (:e expt))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defthmd stories260k-fit03-the-reached-pc98-physical-normalization-bank-matches-every-lane-of-the-actual-reference-ram
  (b* ((rom (acl2::stories260k-fixed-rom))
       (cursor (list 1 0 98 0 0 0 0 0 pos pos))
       (ram (acl2::tp-get :ram sampled)) (tape (acl2::tp-get :tape sampled)))
    (implies (and (equal (s03-pre-head-saved-cursor prior) cursor)
                  (s03-sampled-pre-head-memory-matches-p prior rom sampled greedy tail shadow dirty marks)
                  (equal (len tail) 2) (true-listp (acl2::tp-get :plan sampled))
                  (not (acl2::tp-get :tx sampled)))
      (s03-physical-normalization-matches-reference-p prior ram tape)))
  :hints (("Goal"
           :use (stories260k-fit03-the-related-pre-head-memory-at-pc98-selects-the-actual-reference-logit-clear-clock
                 (:instance acl2::stories260k-fit03-the-ready-logit-clear-and-mac-plan-requires-every-normalized-input-lane-to-be-defined
                            (acl2::lane (s03-physical-normalization-matches-reference-p-witness
                                          prior (acl2::tp-get :ram sampled) (acl2::tp-get :tape sampled)))
                            (acl2::pos pos) (acl2::marks marks))
                 (:instance s03-the-marked-physical-normalization-word-uses-the-real-saved-n-bank
                            (lane (s03-physical-normalization-matches-reference-p-witness
                                    prior (acl2::tp-get :ram sampled) (acl2::tp-get :tape sampled)))
                            (ram (acl2::tp-get :ram sampled)) (tape (acl2::tp-get :tape sampled))
                            (rom (acl2::stories260k-fixed-rom))))
           :in-theory (union-theories '(s03-sampled-pre-head-memory-matches-p acl2::s03-scratch-state-ready-p
                                        acl2::s03-reference-logit-clear-pin-state-p s03-physical-normalization-matches-reference-p
                                        (:e nfix) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
