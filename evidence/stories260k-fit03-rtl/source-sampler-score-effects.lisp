(in-package "SV")
(include-book "source-sampler-score-inputs"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "sampled-reference/sampled/service"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(defund s03-sampler-observed-score-effects (prior pins common owner)
  (b* (((mv next pre &) (s03-configured-source-edge prior pins common))
       ((list reset-n clear & & write index score) (s03-measured-paths *s03-sampler-service-paths* pre))
       (before (s03-service-sampler-state prior))
       (after (s03-service-sampler-state next)))
    (if (and (equal reset-n 1) (equal clear 0) (equal write 1))
        (let ((stored (list :score-store owner index (logext 40 score))))
          (if (equal (car before) 0)
              (list stored (list :score-maximum owner index (logext 40 score) (logext 40 (cadddr after))))
            (list stored)))
      nil)))

(local (defthmd s03-one-configured-sampler-clock-follows-its-actual-measured-inputs
  (b* (((mv next pre &) (s03-configured-source-edge prior pins common))
       (inputs (s03-measured-paths *s03-sampler-service-paths* pre)))
    (equal (s03-service-sampler-state next)
           (s03-sampler-local-clock (s03-service-sampler-state prior) inputs acl2::*s03-packed-sampling-image*)))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-sampler-state-history-is-generated-by-the-measured-sampler-inputs
                            (pins (list pins))))
           :in-theory (union-theories '(s03-sampler-saved-state-history s03-sampler-contact-history
                                        s03-sampler-local-state-history endp cons-equal car-cons cdr-cons)
                                      (theory 'minimal-theory))))))

(defthm stories260k-fit03-the-physical-score-write-and-maximum-effects-match-the-sampled-reference-score-update
  (b* (((mv & pre &) (s03-configured-source-edge prior pins common))
       (saved (s03-service-sampler-state prior))
       (value (logext 40 score))
       (owner (acl2::tp-get :owner reference))
       (next-reference (acl2::ts-score index value reference)))
    (implies (and (s03-typed-sampler-registers-p saved) (equal (car saved) 0)
                  (unsigned-byte-p 9 index) (unsigned-byte-p 40 score)
                  (or (equal index 0)
                      (and (unsigned-byte-p 40 (cadddr saved))
                           (equal (logext 40 (cadddr saved)) (acl2::tp-get :maximum reference))))
                  (equal (s03-measured-paths *s03-sampler-service-paths* pre) (list 1 0 0 seed 1 index score)))
      (equal (s03-sampler-observed-score-effects prior pins common owner)
             (list (list :score-store owner index value)
                   (list :score-maximum owner index value (acl2::tp-get :maximum next-reference))))))
  :hints (("Goal"
           :use (s03-one-configured-sampler-clock-follows-its-actual-measured-inputs
                 (:instance s03-an-accepted-idle-score-clock-is-independent-of-the-inactive-seed-bus
                            (saved (s03-service-sampler-state prior)))
                 (:instance s03-typed-local-score-clock-updates-its-signed-maximum-and-cursor
                            (saved (s03-service-sampler-state prior))))
           :in-theory (e/d (s03-sampler-observed-score-effects acl2::ts-score s03-maximum-word)
                           (s03-service-sampler-state s03-configured-source-edge s03-typed-sampler-registers-p
                            s03-measured-paths s03-local-score-edge s03-sampler-local-clock logext
                            acl2::ts-write-row acl2::ts-row))
           :do-not-induct t))
  :rule-classes nil)
