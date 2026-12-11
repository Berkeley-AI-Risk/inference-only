(in-package "SV")
(include-book "source-sampled-pre-head-intake-command"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-marked-cache-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-exponential-live-invariant"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defund s03-arithmetic-frame-fields-p (frame)
  (equal frame (list (car frame) (cadr frame) (caddr frame) (cadddr frame)
                     (car (cddddr frame)) (cadr (cddddr frame))
                     (caddr (cddddr frame)) (cadddr (cddddr frame)))))

(defund s03-related-pre-head-slot-entry-p (frame tail marks)
  (b* (((list prior & & sampled) frame)
       (cursor (s03-pre-head-saved-cursor prior)))
    (and (s03-arithmetic-frame-fields-p frame)
         (equal (cadddr cursor) 0)
         (s03-matched-pre-issue-intake-frame-p frame cursor tail marks)
         (s03-working-hold-command-frame-p frame)
         (s03-saved-exponential-response-is-safe-p prior)
         (acl2::m5dp-token-list-p (acl2::tp-get :tape sampled))
         (true-listp (acl2::tp-get :plan sampled))
         (equal (len tail) 2)
         (s03-arithmetic-frame-has-the-related-normalization-cache-p frame tail marks))))

(local (defthmd s03-one-threaded-arithmetic-clock-produces-all-eight-frame-fields
  (s03-arithmetic-frame-fields-p (s03-sampled-hold-frame-step pin frame))
  :hints (("Goal"
           :in-theory (union-theories '(s03-arithmetic-frame-fields-p s03-sampled-hold-frame-step
                                        car-cons cdr-cons (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defthmd s03-an-arithmetic-history-returns-all-eight-frame-fields
  (implies (or (consp pins) (s03-arithmetic-frame-fields-p frame))
    (s03-arithmetic-frame-fields-p (s03-sampled-hold-frame-after-pins pins frame)))
  :hints (("Goal"
           :induct (s03-sampled-hold-frame-after-pins pins frame)
           :in-theory (union-theories '(s03-sampled-hold-frame-after-pins
                                        s03-one-threaded-arithmetic-clock-produces-all-eight-frame-fields endp)
                                      (theory 'minimal-theory)))))
