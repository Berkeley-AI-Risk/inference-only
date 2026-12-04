; Keep the literal nine-bit token through the same numbered pins as the observer.
(in-package "SV")

(include-book "native-joint-v2-prefix-storage" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-joint-v2-token-running-control" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-joint-token-nonfetch-strobe" :dir :fit14-rom-context
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-reached-rom-clock-inputs" :dir :fit14-v2-rom-inputs
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defund s14-v2-literal-prefix-retains-the-token-p (prefix)
  (b* (((list prior & & & ref & & & & & &) prefix)
       (view (m5d-vg-cursor-view prior))
       (ram (acl2::tp-get :ram ref)) (tape (acl2::tp-get :tape ref)))
    (and (implies (acl2::m5d-token-latch-needed-by-cursor-p view)
             (unsigned-byte-p 9 (s14-scalar-actual-word :token t prior)))
         (implies (s14-token-embedding-read-cursor-p view)
           (and (s14-fetch-clock-token-matches-the-original-read prior 0 ram tape)
                (s14-fetch-clock-token-matches-the-original-read prior 1 ram tape))))))

(defthmd s14-v2-compulsory-reset-establishes-the-retained-token-invariant
  (s14-v2-literal-prefix-retains-the-token-p (s14-v2-prefix-after-compulsory-reset powerup))
  :hints (("Goal"
    :use ((:instance s14-physical-reset-establishes-the-original-busy-and-tape-length
             (prior (s14-native-cold powerup)) (rx 1))
          (:instance s14-public-busy-and-the-fitted-cursor-use-the-same-old-delay-register
             (prior (s14-public-native-high (s14-native-cold powerup) 0 1))))
    :in-theory (union-theories '(s14-v2-literal-prefix-retains-the-token-p s14-v2-prefix-after-compulsory-reset
          s14-fitted-old-busy-and-length-match acl2::m5d-token-latch-needed-by-cursor-p
          s14-token-embedding-read-cursor-p (:e acl2::tp-reset) (:e acl2::tp-get)
          (:e bitp) (:e equal) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-v2-reached-fetch-has-the-ordinary-old-clock-context
  (b* ((rom (acl2::stories260k-fixed-rom))
       ((list & & & & ref & & & & & past) prefix)
       (age (nfix (acl2::tp-get :age ref))))
    (implies (and (s14-v2-prefix-state-p :x probe rom tape prefix)
                  (s14-v2-prefix-storage-origin-p :x powerup prefix)
                  (s14-v2-prefix-tested-scratch-clocks-p powerup prefix)
                  (equal (acl2::m5ds-phase (list 1 rx) ref) :run) (bitp rx)
                  (or (equal age 0) (equal age 1)))
      (s14-ordinary-fetch-old-clock-context-p past powerup rx)))
  :hints (("Goal"
    :use ((:instance s14-full-cursor-status-covers-the-terminal-clock-non-exp-mask (prior (car prefix))))
    :in-theory (union-theories '(s14-v2-prefix-state-p s14-joined-service-invariant-p
          s14-v2-prefix-storage-origin-p s14-v2-prefix-tested-scratch-clocks-p
          s14-ordinary-fetch-old-clock-context-p (:e equal) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(local
 (defthmd s14-the-running-token-latch-holds-on-every-other-clock
   (implies (and (s14-joint-public-and-storage-alignment rom prior phase ref)
                 (equal (acl2::m5ds-phase (list 1 rx) ref) :run) (bitp rx)
                 (s14-native-non-exp-cursor-status-state-known prior)
                 (not (s14-token-prefetch-cursor-p (m5d-vg-cursor-view prior))))
     (equal (s14-scalar-actual-word :token t (s14-public-native-high prior 1 rx))
            (s14-scalar-actual-word :token t prior)))
   :hints (("Goal"
     :use ((:instance s14-joint-running-cursor-supplies-the-legal-fitted-fetch-coordinates
              (pins (list 1 rx)))
           s14-the-fitted-token-read-strobe-selects-only-pc-one-at-age-zero
           s14-no-running-nonfetch-clock-asserts-the-real-token-read
           (:instance s14-the-token-operand-latch-holds-when-its-fitted-read-is-off (rst 1)))
     :in-theory (union-theories '(s14-joint-public-and-storage-alignment s14-token-prefetch-cursor-p
           member-equal (:e equal) (:e bitp) car-cons cdr-cons)
        (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-v2-an-actual-token-prefetch-installs-and-matches-the-embedding-token
  (b* ((rom (acl2::stories260k-fixed-rom))
       ((list prior & & & ref & & & & & past) prefix)
       (next (s14-v2-prefix-clock :x (list 1 rx) rom prefix))
       (next-ref (car (cddddr next))))
    (implies (and (s14-v2-prefix-state-p :x probe rom tape prefix)
                  (s14-v2-prefix-storage-origin-p :x powerup prefix)
                  (s14-v2-prefix-storage-origin-p :x powerup next)
                  (s14-v2-prefix-tested-scratch-clocks-p powerup prefix)
                  (s14-scalar-literal-clock-history-inputs-p :token past 1 rom
                    (s14-public-native-high (s14-native-cold powerup) 0 1) nil (acl2::tp-reset))
                  (equal (acl2::m5ds-phase (list 1 rx) ref) :run) (bitp rx)
                  (s14-token-prefetch-cursor-p (m5d-vg-cursor-view prior)))
      (and (unsigned-byte-p 9 (s14-scalar-actual-word :token t (car next)))
           (s14-fetch-clock-token-matches-the-original-read (car next) read-rx
                 (acl2::tp-get :ram next-ref) (acl2::tp-get :tape next-ref)))))
  :hints (("Goal"
    :use ((:instance s14-v2-reached-fetch-has-the-ordinary-old-clock-context)
          (:instance s14-reached-pc1-prefetch-installs-the-exact-nine-bit-embedding-token
             (history (caddr (cddddr (cddddr prefix)))) (next-rx read-rx))
          (:instance s14-joint-running-cursor-supplies-the-legal-fitted-fetch-coordinates
             (rom (acl2::stories260k-fixed-rom)) (prior (car prefix))
             (phase (cadddr prefix)) (ref (car (cddddr prefix))) (pins (list 1 rx))))
    :in-theory (union-theories '(s14-v2-prefix-state-p s14-joined-service-invariant-p
          s14-joint-defined-scratch-p s14-joint-public-and-storage-alignment
          s14-v2-prefix-storage-origin-p s14-v2-prefix-clock s14-token-prefetch-cursor-p
          (:e equal) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-v2-the-next-checked-pin-preserves-the-retained-token
  (b* ((rom (acl2::stories260k-fixed-rom))
       ((list prior & & & ref & & & & & past) prefix)
       (next (s14-v2-prefix-clock :x pins rom prefix)))
    (implies (and (s14-v2-prefix-state-p :x probe rom tape prefix)
                  (s14-v2-prefix-state-p :x probe rom tape next)
                  (s14-v2-prefix-tested-scratch-clocks-p powerup prefix)
                  (s14-v2-prefix-storage-origin-p :x powerup prefix)
                  (s14-v2-prefix-storage-origin-p :x powerup next)
                  (s14-v2-literal-prefix-retains-the-token-p prefix)
                  (s14-scalar-literal-clock-history-inputs-p :token past 1 rom
                    (s14-public-native-high (s14-native-cold powerup) 0 1) nil (acl2::tp-reset))
                  (equal pins (list (car pins) (cadr pins))) (bitp (car pins)) (bitp (cadr pins))
                  (implies (equal (acl2::m5ds-phase pins ref) :run)
                    (m5d-vg-known-words (s14-public-native-base 1 (cadr pins) prior))))
      (s14-v2-literal-prefix-retains-the-token-p next)))
  :hints (("Goal"
    :cases ((equal (acl2::m5ds-phase pins (car (cddddr prefix))) :run))
    :use ((:instance s14-v2-an-actual-token-prefetch-installs-and-matches-the-embedding-token
             (rx (cadr pins)) (read-rx 0))
          (:instance s14-v2-an-actual-token-prefetch-installs-and-matches-the-embedding-token
             (rx (cadr pins)) (read-rx 1))
          (:instance s14-the-running-token-latch-holds-on-every-other-clock
             (rom (acl2::stories260k-fixed-rom)) (prior (car prefix)) (phase (cadddr prefix))
             (ref (car (cddddr prefix))) (rx (cadr pins)))
          (:instance s14-the-actual-running-cursor-identifies-the-token-prefetch-edge
             (rom (acl2::stories260k-fixed-rom)) (prior (car prefix)) (phase (cadddr prefix))
             (ref (car (cddddr prefix))) (rx (cadr pins)))
          (:instance s14-joined-original-running-clock-supplies-the-checked-engine-health
             (rom (acl2::stories260k-fixed-rom)) (prior (car prefix)) (phase (cadddr prefix))
             (ref (car (cddddr prefix))))
          (:instance s14-parked-clock-leaves-no-immediate-token-latch-use
             (rom (acl2::stories260k-fixed-rom)) (prior (car prefix)) (phase (cadddr prefix))
             (edge (caddr prefix)) (ref (car (cddddr prefix))))
          (:instance s14-an-embedding-rom-read-requires-the-retained-token
             (view (m5d-vg-cursor-view (s14-public-native-high (car prefix) (car pins) (cadr pins)))))
          (:instance s14-full-cursor-status-covers-the-terminal-clock-non-exp-mask (prior (car prefix)))
          (:instance acl2::m5ds-phase-run-has-old-busy (acl2::pins pins) (acl2::s (car (cddddr prefix))))
          (:instance s14-sampled-uart-registers-and-post-snapshot-are-physical (prior (car prefix)) (sample pins)))
    :in-theory (union-theories '(s14-v2-prefix-state-p s14-v2-prefix-clock
          s14-joined-service-invariant-p s14-joint-defined-scratch-p
          s14-v2-literal-prefix-retains-the-token-p (:e equal) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
