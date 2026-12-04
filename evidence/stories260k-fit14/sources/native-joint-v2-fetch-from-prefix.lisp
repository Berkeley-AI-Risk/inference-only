; Source every current FETCH operand from the same compulsory-reset history.
(in-package "SV")

(include-book "native-joint-v2-token-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-joint-v2-fetch-sample" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-joint-reached-fetch-bank-completion" :dir :fit14-v2-fetch-banks
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local
 (defthmd s14-v2-an-original-running-prefix-has-the-busy-cursor
   (implies (and (s14-joint-public-and-storage-alignment rom prior phase ref)
                 (equal (acl2::m5ds-phase (list 1 rx) ref) :run))
     (equal (car (m5d-vg-cursor-view prior)) 1))
   :hints (("Goal"
     :use ((:instance acl2::m5ds-phase-run-has-old-busy (acl2::pins (list 1 rx)) (acl2::s ref))
           s14-a-reached-live-cursor-supplies-its-own-original-public-busy-bit
           s14-public-busy-and-the-fitted-cursor-use-the-same-old-delay-register)
     :in-theory (union-theories '(s14-joint-public-and-storage-alignment s14-joint-service-agrees
           m5ds-cursor-cache-and-tape (:e equal)) (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-v2-reached-fetch-uses-the-checked-physical-and-reference-words
  (b* ((rom (acl2::stories260k-fixed-rom))
       ((list prior & & & ref marks & & & & past) prefix)
       (view (m5d-vg-cursor-view prior)) (pc (nth 2 view))
       (age (nfix (acl2::tp-get :age ref)))
       (initial (s14-public-native-high (s14-native-cold powerup) 0 1)))
    (implies (and (s14-v2-prefix-state-p :x probe rom tape prefix)
                  (s14-v2-prefix-storage-origin-p :x powerup prefix)
                  (s14-v2-prefix-tested-scratch-clocks-p powerup prefix)
                  (s14-v2-literal-prefix-retains-the-token-p prefix)
                  (s14-ordinary-fetch-past-scalar-clocks-p *s14-effect-banks* past powerup)
                  (s14-scalar-literal-clock-history-inputs-p :a past 1 rom initial nil (acl2::tp-reset))
                  (bitp rx) (equal (acl2::m5ds-phase (list 1 rx) ref) :run)
                  (or (equal age 0) (equal age 1)))
      (and (s14-reached-fetch-bank-clock-input-list-p *s14-fetch-history-banks* past powerup rx)
           (s14-checked-fetch-sample-p prior rx ref)
           (s14-fetch-selected-field-known-p pc age (s14-public-native-base 1 rx prior))
           (s14-fitted-fetch-payloads-agree-with-original-instruction prior rx rom ref)
           (s14-joint-service-sample-ready (list 1 rx) rom prior ref)
           (s14-joined-exp-selected-fetch-p (list 1 rx) rom prior ref marks))))
  :hints (("Goal"
    :use ((:instance s14-v2-reached-fetch-has-the-ordinary-old-clock-context)
          (:instance s14-v2-an-original-running-prefix-has-the-busy-cursor
             (rom (acl2::stories260k-fixed-rom)) (prior (car prefix))
             (phase (cadddr prefix)) (ref (car (cddddr prefix))))
          (:instance s14-joint-running-cursor-supplies-the-legal-fitted-fetch-coordinates
             (rom (acl2::stories260k-fixed-rom)) (prior (car prefix))
             (phase (cadddr prefix)) (ref (car (cddddr prefix))) (pins (list 1 rx)))
          (:instance s14-all-reached-fetch-banks-have-the-original-selected-clock-inputs
             (history (caddr (cddddr (cddddr prefix))))
             (winner (cadr (cddddr (cddddr prefix)))))
          (:instance s14-fit14-fetch-old-prefix-carries-each-defined-scalar
             (history (caddr (cddddr (cddddr prefix)))) (scratch-bank :x) (bank :a))
          s14-v2-prefix-selected-fetch-supplies-the-common-clock-observations)
    :cases ((equal rx 0) (equal (nfix (acl2::tp-get :age (car (cddddr prefix)))) 0))
    :in-theory (union-theories '(s14-v2-prefix-state-p s14-joined-service-invariant-p
          s14-joint-defined-scratch-p s14-joint-public-and-storage-alignment
          s14-v2-prefix-storage-origin-p s14-v2-prefix-tested-scratch-clocks-p
          s14-reached-special-fetch-clock-p s14-v2-literal-prefix-retains-the-token-p
          acl2::m5d-token-latch-needed-by-cursor-p s14-token-embedding-read-cursor-p
          s14-joined-exp-selected-fetch-p posp (:e posp) bitp (:e bitp) (:e equal) (:e assoc-equal)
          car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
