(in-package "SV")
(include-book "source-sampled-parked-core-safety"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-reset-to-service"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-parked-reply-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-step-related-launch"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund s03-reusable-sampled-parked-state-p (source ghost reference cursor rom)
  (let ((tape (acl2::tp-get :tape reference)))
    (and (s03-sampled-parked-command-state-p source ghost reference cursor)
         (s03-sampled-ready-cache-state-p source reference rom)
         (s03-sampled-parked-core-safety-p source)
         (s03-saved-settings-payload-matches-reference-p source reference)
         (acl2::s03-reference-settings-deadline-p reference)
         (true-listp tape) (acl2::m5dp-token-list-p tape)
         (acl2::s03-sampled-tape-capacity-p reference)
         (acl2::s03-sampled-tape-has-an-uncached-suffix-p reference))))

(defthmd s03-the-restart-state-from-reset-has-the-reusable-parked-invariants
  (implies (s03-restartable-sampled-service-p source ghost reference cursor rom)
    (s03-reusable-sampled-parked-state-p source ghost reference cursor rom))
  :hints (("Goal"
           :in-theory (union-theories '(s03-restartable-sampled-service-p s03-reusable-sampled-parked-state-p
                                        s03-sampled-parked-service-matches-p s03-sampled-parked-command-state-p
                                        s03-sampled-ready-cache-state-p s03-sampled-parked-core-safety-p
                                        (:e car) (:e cdr) (:e not))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))

(defthmd s03-a-reactivated-parked-state-supplies-the-physical-step-arguments
  (let ((tape (acl2::tp-get :tape reference)))
    (implies (and (s03-reusable-sampled-parked-state-p source ghost reference cursor rom)
                  (not (acl2::tp-get :tx reference)) (consp tape) (<= (len tape) 128))
      (and (s03-related-step-launch-entry-p source ghost reference cursor rom)
           (s03-typed-idle-engine-p :divider (s03-iterative-engine-saved :divider source))
           (s03-typed-idle-engine-p :root (s03-iterative-engine-saved :root source))
           (acl2::m5dp-token-list-p tape)
           (s03-saved-exponential-response-is-safe-p source))))
  :hints (("Goal"
           :in-theory (union-theories '(s03-reusable-sampled-parked-state-p s03-sampled-parked-core-safety-p
                                        s03-related-step-launch-entry-p)
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))

(defthmd s03-a-reusable-parked-state-with-an-empty-parser-and-wait-is-ready-to-transmit
  (implies (and (s03-reusable-sampled-parked-state-p source ghost reference cursor rom)
                (not (acl2::tp-get :partial reference)) (equal (acl2::tp-get :wait reference) 0))
    (s03-related-parked-reply-state-p source ghost reference cursor rom))
  :hints (("Goal"
           :in-theory (e/d (s03-reusable-sampled-parked-state-p s03-related-parked-reply-state-p
                            acl2::s03-sampled-tape-capacity-p unsigned-byte-p integer-range-p)
                           (s03-sampled-ready-cache-state-p s03-sampled-parked-command-state-p acl2::tp-get))
           :do-not '(preprocess)
           :do-not-induct t)))
