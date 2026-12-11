(in-package "SV")
(include-book "source-sampled-head-mac-score-port"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampler-score-effects"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-the-actual-sampler-state-follows-the-measured-configuration-clock
  (b* (((mv next pre &) (s03-configured-source-edge prior pin common)))
    (equal (s03-service-sampler-state next)
           (s03-sampler-local-clock (s03-service-sampler-state prior)
             (s03-measured-paths *s03-sampler-service-paths* pre) acl2::*s03-packed-sampling-image*)))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-sampler-state-history-is-generated-by-the-measured-sampler-inputs
                            (pins (list pin))))
           :in-theory (union-theories '(s03-sampler-saved-state-history s03-sampler-contact-history
                                        s03-sampler-local-state-history endp cons-equal car-cons cdr-cons)
                                      (theory 'minimal-theory))))))

(local (defthmd s03-a-released-sampler-input-vector-without-a-write-has-no-score-effects
  (b* (((mv & pre &) (s03-configured-source-edge prior pin common)))
    (implies (equal (s03-measured-paths *s03-sampler-service-paths* pre)
                    (list 1 0 0 seed 0 row value))
      (equal (s03-sampler-observed-score-effects prior pin common owner) nil)))
  :hints (("Goal"
           :in-theory (union-theories '(s03-sampler-observed-score-effects (:e equal) car-cons cdr-cons)
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(make-event
  (b* ((rom '(acl2::stories260k-fixed-rom))
       (common '(s260-source-configuration))
       (cfg '(s03-configured-source-edge prior pin (s260-source-configuration)))
       (input `(s03-measured-paths *s03-sampler-service-paths* (mv-nth 1 ,cfg)))
       (saved '(s03-service-sampler-state prior))
       (after `(s03-service-sampler-state (mv-nth 0 ,cfg)))
       (age '(acl2::tp-get :age reference))
       (index '(acl2::tp-get :index reference))
       (row `(floor ,index 64)) (col `(mod ,index 64))
       (store `(and (equal ,age 7) (equal ,col 63)))
       (raw '(nth 7 (s03-physical-head-mac-registers prior)))
       (score `(loghead 40 ,raw))
       (effects `(s03-sampler-observed-score-effects prior pin ,common (acl2::tp-get :owner reference)))
       (next-ref `(acl2::ts-score ,row value reference))
       (conditions `((s03-related-live-head-observer-state-p prior pos ghost reference tx-cursor)
                     (acl2::s03-reference-logit-pin-state-p ,rom pos reference)
                     (acl2::tp-pins-p (list pin)) (equal (car pin) 1)
                     (not (acl2::s03-sampled-reference-receives-clear-p reference)))))
    `(progn
       (defthmd stories260k-fit03-nonfinal-column-mac-clocks-hold-the-idle-sampler-and-emit-no-score-effects
         (implies (and ,@conditions (not ,store))
           (and (equal ,after ,saved) (equal ,effects nil)))
         :hints (("Goal"
                  :use (stories260k-fit03-related-released-mac-clocks-present-only-the-final-column-to-the-score-registers
                        (:instance s03-a-released-sampler-input-vector-without-a-write-has-no-score-effects
                                   (common ,common) (owner (acl2::tp-get :owner reference))
                                   (seed (nth 3 ,input)) (row ,row) (value (nth 6 ,input)))
                        (:instance s03-the-actual-sampler-state-follows-the-measured-configuration-clock (common ,common))
                        (:instance s03-released-idle-sampler-with-no-writes-holds-all-saved-registers
                                   (saved ,saved) (seed (nth 3 ,input)) (index ,row) (score (nth 6 ,input))
                                   (rom acl2::*s03-packed-sampling-image*))
                        (:instance s03-source-and-local-sampler-clock-vectors-have-the-declared-four-state-widths (env prior)))
                  :in-theory (union-theories '(s03-related-live-head-observer-state-p (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t)))
       (defthmd stories260k-fit03-a-final-column-mac-clock-observes-the-exact-score-and-next-signed-maximum
         (implies (and ,@conditions ,store (unsigned-byte-p 64 ,raw) (signed-byte-p 40 value)
                       (equal ,score (loghead 40 value))
                       (or (equal ,row 0)
                           (and (unsigned-byte-p 40 (cadddr ,saved))
                                (equal (logext 40 (cadddr ,saved)) (acl2::tp-get :maximum reference)))))
           (and (equal ,effects
                       (list (list :score-store (acl2::tp-get :owner reference) ,row value)
                             (list :score-maximum (acl2::tp-get :owner reference) ,row value
                                   (acl2::tp-get :maximum ,next-ref))))
                (unsigned-byte-p 40 (cadddr ,after))
                (equal (logext 40 (cadddr ,after)) (acl2::tp-get :maximum ,next-ref))))
         :hints (("Goal"
                  :use (stories260k-fit03-related-released-mac-clocks-present-only-the-final-column-to-the-score-registers
                        stories260k-fit03-each-related-released-mac-clock-measures-the-exact-tied-slot-coordinate
                        (:instance stories260k-fit03-the-physical-score-write-and-maximum-effects-match-the-sampled-reference-score-update
                                   (pins pin) (common ,common) (index ,row) (score ,score) (seed (nth 3 ,input)))
                        (:instance s03-the-actual-sampler-state-follows-the-measured-configuration-clock (common ,common))
                        (:instance s03-typed-local-score-clock-updates-its-signed-maximum-and-cursor
                                   (saved ,saved) (index ,row) (score ,score))
                        (:instance s03-an-accepted-idle-score-clock-is-independent-of-the-inactive-seed-bus
                                   (saved ,saved) (index ,row) (score ,score) (seed (nth 3 ,input)))
                        (:instance s03-source-and-local-sampler-clock-vectors-have-the-declared-four-state-widths (env prior))
                        (:instance bitops::unsigned-byte-p-of-loghead (bitops::size 40) (bitops::size1 40) (bitops::i ,raw))
                        (:instance bitops::cancel-loghead-under-logext (bitops::m 40) (bitops::n 40) (bitops::x value)))
                  :in-theory (union-theories '(s03-related-live-head-observer-state-p s03-released-tied-logit-clock-p
                                               s03-sampler-observed-score-effects acl2::logext-identity
                                               cons-equal car-cons cdr-cons
                                               (:e posp) (:e nfix) (:e <) (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))))
