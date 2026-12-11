(in-package "SV")
(include-book "source-sampled-exponential-live-invariant"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-exponential-request"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defthmd stories260k-fit03-a-released-pre-head-clock-outside-the-two-lookup-requests-keeps-the-exponential-response-safe
  (b* ((common (s260-source-configuration))
       (env (s03-source-edge-environment prior pin common))
       ((mv next pre &) (s03-work-edge env))
       (cursor (list 1 0 pc age i j k ell pos limit)))
    (implies (and (s14-progress-domain cursor) (equal (s03-pre-head-saved-cursor prior) cursor)
                  (< pc 98) (equal (car pin) 1) (equal (s03-head-contact "cancel" pre) 0)
                  (not (and (equal age 1) (member-equal pc '(48 76))))
                  (s03-saved-exponential-response-is-safe-p prior))
      (s03-saved-exponential-response-is-safe-p next)))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-released-pre-head-clocks-request-the-exponential-lut-only-at-the-two-age-one-sites
                            (common (s260-source-configuration)))
                 stories260k-fit03-a-released-exponential-clock-preserves-the-saved-response-invariant)
           :in-theory (union-theories '(s03-trained-work-edge (:e equal)) (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
