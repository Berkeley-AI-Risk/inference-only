; The age-one decoder reads the latch installed by the preceding age-zero clock.
(in-package "SV")

(include-book "native-fetch-reached-scalars" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-fetch-selected-fields" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-joint-exp-scalar-input" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-joint-exp-issue-valid" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-joint-exp-literal-bindings" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "reference-fitted-scalar-fetch-widths" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags nil)
(include-book "native-scalar-embedding-token" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system :uncertified-okp nil
                     :skip-proofs-okp nil :defaxioms-okp nil))

(local
 (defthmd s14-fetch-scratch-prefix-advances-by-its-final-sampled-clock
   (let ((old (s14-joint-defined-scratch-prefix bank history edge rom prior phase ref marks defined)))
     (implies (natp edge)
       (equal (s14-joint-defined-scratch-prefix bank (append history (list pins))
                edge rom prior phase ref marks defined)
              (s14-joint-defined-scratch-prefix bank (list pins) (+ edge (len history)) rom
                (car old) (cadr old) (caddr old) (cadddr old) (car (cddddr old))))))
   :hints (("Goal"
     :induct (s14-joint-defined-scratch-prefix bank history edge rom prior phase ref marks defined)
     :in-theory (e/d (s14-joint-defined-scratch-prefix)
                    (s14-public-native-high s14-routed-uart-phase-next acl2::m5ds-next
                     s14-original-service-cold-marks-next s14-scratch-service-defined-next))))))

(defthmd s14-fetch-old-prefix-appends-the-literal-physical-and-original-clock
  (b* ((rom (acl2::stories260k-fixed-rom))
       (old (s14-fetch-storage-prefix bank history powerup))
       (new (s14-fetch-storage-prefix bank (append history (list pins)) powerup))
       (prior (car old)) (ref (caddr old)))
    (and (equal (car new) (s14-public-native-high prior (car pins) (cadr pins)))
         (equal (caddr new) (acl2::m5ds-next pins (1+ (len history)) rom ref))))
  :hints (("Goal"
    :use ((:instance s14-fetch-scratch-prefix-advances-by-its-final-sampled-clock
            (edge 1) (rom (acl2::stories260k-fixed-rom))
            (prior (s14-public-native-high (s14-native-cold powerup) 0 1))
            (phase nil) (ref (acl2::tp-reset)) (marks nil) (defined nil)))
    :in-theory (union-theories '(s14-fetch-storage-prefix s14-joint-defined-scratch-prefix
          (:e endp) (:e equal) (:e natp) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-old-scalar-prefix-supplies-the-dependent-exp-a
  (b* ((rom (acl2::stories260k-fixed-rom))
       (initial (s14-public-native-high (s14-native-cold powerup) 0 1))
       (old (s14-fetch-storage-prefix :x history powerup))
       (prior (car old)) (ref (caddr old))
       (next (s14-public-native-high prior (car pins) (cadr pins)))
       (next-ref (acl2::m5ds-next pins edge rom ref)))
    (implies (and (s14-scratch-service-history-inputs history 1 rom initial (acl2::tp-reset))
                  (s14-scalar-literal-clock-history-inputs-p :a history 1 rom initial nil (acl2::tp-reset))
                  (bitp (cadr pins))
                  (acl2::m5ds-exclusive-reference-owner-p ref)
                  (s14-native-non-exp-cursor-status-state-known prior))
      (s14-live-original-exp-operand-bits-match-p next next-ref rom)))
  :hints (("Goal"
    :use ((:instance s14-fetch-reached-scratch-cache-and-tape-agree-at-the-same-old-prefix (bank :x) (probe 0))
          (:instance s14-fit14-fetch-old-prefix-carries-each-defined-scalar (bank :a) (scratch-bank :x))
          (:instance s14-running-lookup-request-has-the-original-a-bits-from-its-prefetch
            (rom (acl2::stories260k-fixed-rom))
            (prior (car (s14-fetch-storage-prefix :x history powerup)))
            (phase (cadr (s14-fetch-storage-prefix :x history powerup)))
            (ref (caddr (s14-fetch-storage-prefix :x history powerup)))
            (marks (cadddr (s14-fetch-storage-prefix :x history powerup)))))
    :in-theory (union-theories '((:e assoc-equal) (:e natp) (:e equal))
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-old-scalar-prefix-supplies-the-dependent-embedding-token
  (b* ((rom (acl2::stories260k-fixed-rom))
       (initial (s14-public-native-high (s14-native-cold powerup) 0 1))
       (old (s14-fetch-storage-prefix :x history powerup))
       (prior (car old)) (ref (caddr old)) (marks (cadddr old))
       (next (s14-public-native-high prior 1 rx))
       (next-ref (acl2::m5ds-next (list 1 rx) edge rom ref))
       (ram (acl2::tp-get :ram ref)) (tape (acl2::tp-get :tape ref)))
    (implies (and (s14-scalar-literal-clock-history-inputs-p :token history 1 rom initial nil (acl2::tp-reset))
                  (acl2::s14-word-defined '(:token) marks)
                  (unsigned-byte-p 9 (acl2::tp-read '(:token) ram rom tape))
                  (bitp rx) (equal (car (s14-scalar-clock-word :token prior 1 rx)) 1)
                  (equal (acl2::m5ds-phase (list 1 rx) ref) :run)
                  (equal (nfix (acl2::tp-get :age ref)) 0))
      (s14-fetch-clock-token-matches-the-original-read next next-rx
        (acl2::tp-get :ram next-ref) (acl2::tp-get :tape next-ref))))
  :hints (("Goal"
    :use ((:instance s14-fit14-fetch-old-prefix-carries-each-defined-scalar (bank :token) (scratch-bank :x))
          (:instance s14-a-fitted-token-fetch-supplies-the-exact-original-embedding-token-on-the-next-sample
            (rom (acl2::stories260k-fixed-rom))
            (prior (car (s14-fetch-storage-prefix :x history powerup)))
            (marks (cadddr (s14-fetch-storage-prefix :x history powerup)))
            (ram (acl2::tp-get :ram (caddr (s14-fetch-storage-prefix :x history powerup))))
            (tape (acl2::tp-get :tape (caddr (s14-fetch-storage-prefix :x history powerup)))))
          (:instance s14-fetch-original-clock-advances-age-and-keeps-the-transaction
            (rom (acl2::stories260k-fixed-rom))
            (ref (caddr (s14-fetch-storage-prefix :x history powerup))))
          (:instance s14-original-run-has-no-accepted-clear
            (pins (list 1 rx)) (ref (caddr (s14-fetch-storage-prefix :x history powerup))))
          (:instance acl2::m5ds-phase-run-has-old-busy
            (acl2::pins (list 1 rx)) (acl2::s (caddr (s14-fetch-storage-prefix :x history powerup)))))
    :in-theory (union-theories '(s14-fetch-clock-token-matches-the-original-read acl2::m5ds-next
          (:e assoc-equal) (:e natp) (:e equal))
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(local
 (defthmd s14-live-coordinate-age-is-its-natural-normalization
   (implies (acl2::m5d-live-coordinate-p pc age i j k ell pos limit)
     (equal (nfix age) age))
   :hints (("Goal"
     :in-theory (union-theories '(acl2::m5d-live-coordinate-p acl2::nfix-when-natp)
       (theory 'minimal-theory))))))

(defthmd s14-reached-age-one-exp-input-uses-the-exact-old-a-bits
  (b* ((rom (acl2::stories260k-fixed-rom)) (pins (list 1 rx))
       (old (s14-fetch-storage-prefix :x history powerup))
       (prior (car old)) (ref (caddr old))
       (pc (nth 2 (m5d-vg-cursor-view prior))))
    (implies (and (s14-scratch-service-history-inputs history 1 rom
                    (s14-public-native-high (s14-native-cold powerup) 0 1) (acl2::tp-reset))
                  (bitp rx) (s14-native-non-exp-cursor-status-state-known prior)
                  (equal (acl2::m5ds-phase pins ref) :run)
                  (equal (nfix (acl2::tp-get :age ref)) 1)
                  (or (equal pc 48) (equal pc 76))
                  (s14-live-original-exp-operand-bits-match-p prior ref rom))
      (s14-fetch-history-exp-selected-input-p prior rx ref)))
  :hints (("Goal"
    :use ((:instance s14-fetch-reached-scratch-cache-and-tape-agree-at-the-same-old-prefix (bank :x) (probe 0))
          (:instance s14-fetch-storage-prefix-has-the-original-service-endpoint (bank :x))
          (:instance s14-aligned-original-running-service-supplies-the-literal-fetch-cursor-and-tape-limit
            (pins (list 1 rx)) (prior (car (s14-fetch-storage-prefix :x history powerup)))
            (phase (cadr (s14-fetch-storage-prefix :x history powerup)))
            (ref (caddr (s14-fetch-storage-prefix :x history powerup))))
          (:instance s14-joint-running-effect-cursor-and-transaction-are-the-original
            (rom (acl2::stories260k-fixed-rom)) (pins (list 1 rx))
            (prior (car (s14-fetch-storage-prefix :x history powerup)))
            (phase (cadr (s14-fetch-storage-prefix :x history powerup)))
            (ref (caddr (s14-fetch-storage-prefix :x history powerup))))
          (:instance s14-running-original-lookup-opcode-is-the-fitted-template-operation
            (rom (acl2::stories260k-fixed-rom)) (pins (list 1 rx))
            (prior (car (s14-fetch-storage-prefix :x history powerup)))
            (phase (cadr (s14-fetch-storage-prefix :x history powerup)))
            (ref (caddr (s14-fetch-storage-prefix :x history powerup))))
          (:instance s14-a-paired-age-one-original-lookup-raises-the-fitted-request
            (rom (acl2::stories260k-fixed-rom)) (pins (list 1 rx))
            (prior (car (s14-fetch-storage-prefix :x history powerup)))
            (phase (cadr (s14-fetch-storage-prefix :x history powerup)))
            (ref (caddr (s14-fetch-storage-prefix :x history powerup))))
          (:instance s14-live-coordinate-age-is-its-natural-normalization
            (age (nth 3 (m5d-vg-cursor-view (car (s14-fetch-storage-prefix :x history powerup)))))
            (pc (nth 2 (m5d-vg-cursor-view (car (s14-fetch-storage-prefix :x history powerup)))))
            (i (nth 4 (m5d-vg-cursor-view (car (s14-fetch-storage-prefix :x history powerup)))))
            (j (nth 5 (m5d-vg-cursor-view (car (s14-fetch-storage-prefix :x history powerup)))))
            (k (nth 6 (m5d-vg-cursor-view (car (s14-fetch-storage-prefix :x history powerup)))))
            (ell (nth 7 (m5d-vg-cursor-view (car (s14-fetch-storage-prefix :x history powerup)))))
            (pos (nth 8 (m5d-vg-cursor-view (car (s14-fetch-storage-prefix :x history powerup)))))
            (limit (nth 9 (m5d-vg-cursor-view (car (s14-fetch-storage-prefix :x history powerup))))))
          (:instance acl2::m5d-original-reached-exp-age-one-a-read-fits-signed64
            (acl2::history history) (acl2::edge 1)
            (acl2::pc (nth 2 (m5d-vg-cursor-view (car (s14-fetch-storage-prefix :x history powerup)))))
            (acl2::i (nth 4 (m5d-vg-cursor-view (car (s14-fetch-storage-prefix :x history powerup)))))
            (acl2::j (nth 5 (m5d-vg-cursor-view (car (s14-fetch-storage-prefix :x history powerup)))))
            (acl2::k (nth 6 (m5d-vg-cursor-view (car (s14-fetch-storage-prefix :x history powerup)))))
            (acl2::ell (nth 7 (m5d-vg-cursor-view (car (s14-fetch-storage-prefix :x history powerup)))))
            (acl2::pos (nth 8 (m5d-vg-cursor-view (car (s14-fetch-storage-prefix :x history powerup)))))
            (acl2::limit (nth 9 (m5d-vg-cursor-view (car (s14-fetch-storage-prefix :x history powerup))))))
          (:instance s14-exact-scalar-a-bits-supply-the-qualified-literal-exp-fetch
            (prior (car (s14-fetch-storage-prefix :x history powerup)))
            (ref (caddr (s14-fetch-storage-prefix :x history powerup)))))
    :in-theory (union-theories '(s14-fetch-history-exp-selected-input-p
          s14-fetch-reference-cursor-aligned-p s14-live-original-exp-operand-bits-match-p
          s14-joint-public-and-storage-alignment acl2::m5d-engine-valid
          s14-live-coordinate-age-is-its-natural-normalization
          acl2::nfix-when-natp
          (:e assoc-equal) (:e natp) (:e equal)
          (:e nfix) (:e nth) (:e car) (:e cdr) (:e consp) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
