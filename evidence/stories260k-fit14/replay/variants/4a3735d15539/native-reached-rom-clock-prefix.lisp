; Sample the immutable fetch clock using only the original service and earlier storage.
(in-package "SV")

(include-book "native-reached-rom-clock-rows" :uncertified-okp nil
              :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/bitops/ihsext-basics" :dir :system
                     :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil))

(defthmd s14-reached-rom-clock-uses-the-original-running-cursor-and-permit
  (b* ((rom (acl2::stories260k-fixed-rom))
       (old (s14-fetch-storage-prefix :x history powerup))
       (prior (car old)) (phase (cadr old)) (ref (caddr old))
       (view (m5d-vg-cursor-view prior))
       (pc (nth 2 view)) (age (nfix (acl2::tp-get :age ref))))
    (implies (s14-ordinary-fetch-old-clock-context-p history powerup rx)
      (and (s14-joint-public-and-storage-alignment rom prior phase ref)
           (bitp rx) (s14-native-legal-control-statep prior)
           (s14-native-non-exp-cursor-status-state-known prior)
           (m5d-vg-uncancelled prior rx)
           (s14-progress-domain view)
           (natp pc) (< pc 104)
           (or (equal age 0) (equal age 1))
           (s14-fetch-source-cursor-p pc age view)
           (equal view (list 1 0 pc age (nth 4 view) (nth 5 view) (nth 6 view)
                             (nth 7 view) (nth 8 view) (nth 9 view)))
           (s14-fetch-reference-cursor-aligned-p prior ref)
           (equal (len (acl2::tp-get :tape ref)) (1+ (nth 9 view))))))
  :hints (("Goal"
    :use ((:instance s14-fetch-reached-scratch-cache-and-tape-agree-at-the-same-old-prefix
             (bank :x) (probe 0))
          (:instance s14-joint-running-effect-cursor-and-transaction-are-the-original
             (rom (acl2::stories260k-fixed-rom)) (pins (list 1 rx))
             (prior (car (s14-fetch-storage-prefix :x history powerup)))
             (phase (cadr (s14-fetch-storage-prefix :x history powerup)))
             (ref (caddr (s14-fetch-storage-prefix :x history powerup))))
          (:instance s14-joint-running-cursor-supplies-the-legal-fitted-fetch-coordinates
             (rom (acl2::stories260k-fixed-rom)) (pins (list 1 rx))
             (prior (car (s14-fetch-storage-prefix :x history powerup)))
             (phase (cadr (s14-fetch-storage-prefix :x history powerup)))
             (ref (caddr (s14-fetch-storage-prefix :x history powerup))))
          (:instance s14-aligned-original-running-service-supplies-the-literal-fetch-cursor-and-tape-limit
             (pins (list 1 rx))
             (prior (car (s14-fetch-storage-prefix :x history powerup)))
             (phase (cadr (s14-fetch-storage-prefix :x history powerup)))
             (ref (caddr (s14-fetch-storage-prefix :x history powerup))))
          (:instance s14-aligned-original-running-clock-has-released-physical-permit
             (rom (acl2::stories260k-fixed-rom)) (pins (list 1 rx))
             (prior (car (s14-fetch-storage-prefix :x history powerup)))
             (phase (cadr (s14-fetch-storage-prefix :x history powerup)))
             (ref (caddr (s14-fetch-storage-prefix :x history powerup))))
          (:instance s14-event-routed-one-pre
             (prior (car (s14-fetch-storage-prefix :x history powerup))) (rst 1)))
    :in-theory (union-theories '(s14-ordinary-fetch-old-clock-context-p
          s14-joint-public-and-storage-alignment s14-fetch-reference-cursor-aligned-p
          m5d-vg-uncancelled (:e bitp) (:e equal) (:e natp) (:e assoc-equal) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(local
 (defthmd s14-reached-pc1-original-token-is-nine-bits
   (b* ((rom (acl2::stories260k-fixed-rom))
        (old (s14-fetch-storage-prefix :x history powerup))
        (prior (car old)) (ref (caddr old)))
     (implies (and (s14-ordinary-fetch-old-clock-context-p history powerup rx)
                   (equal (nth 2 (m5d-vg-cursor-view prior)) 1))
       (unsigned-byte-p 9 (acl2::tp-read '(:token) (acl2::tp-get :ram ref)
                              rom (acl2::tp-get :tape ref)))))
   :hints (("Goal"
     :use (s14-reached-rom-clock-uses-the-original-running-cursor-and-permit
           (:instance s14-fetch-storage-prefix-has-the-original-service-endpoint (bank :x))
           (:instance acl2::m5d-original-reached-pc1-embedding-token-read-fits-unsigned9
              (acl2::history history) (acl2::edge 1)
              (acl2::age (nth 3 (m5d-vg-cursor-view (car (s14-fetch-storage-prefix :x history powerup)))))
              (acl2::i (nth 4 (m5d-vg-cursor-view (car (s14-fetch-storage-prefix :x history powerup)))))
              (acl2::j (nth 5 (m5d-vg-cursor-view (car (s14-fetch-storage-prefix :x history powerup)))))
              (acl2::k (nth 6 (m5d-vg-cursor-view (car (s14-fetch-storage-prefix :x history powerup)))))
              (acl2::ell (nth 7 (m5d-vg-cursor-view (car (s14-fetch-storage-prefix :x history powerup)))))
              (acl2::pos (nth 8 (m5d-vg-cursor-view (car (s14-fetch-storage-prefix :x history powerup)))))
              (acl2::limit (nth 9 (m5d-vg-cursor-view (car (s14-fetch-storage-prefix :x history powerup)))))))
     :in-theory (union-theories '(s14-fetch-reference-cursor-aligned-p (:e equal))
        (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-nine-bit-token-is-unchanged-in-the-ten-bit-latch
   (implies (unsigned-byte-p 9 word)
     (equal (loghead 10 word) word))
   :hints (("Goal"
     :use ((:instance acl2::loghead-identity (acl2::size 10) (acl2::i word)))
     :in-theory (e/d (unsigned-byte-p integer-range-p) (acl2::loghead-identity))
     :do-not-induct t))))

(defthmd s14-reached-pc1-prefetch-installs-the-exact-nine-bit-embedding-token
  (b* ((rom (acl2::stories260k-fixed-rom))
       (initial (s14-public-native-high (s14-native-cold powerup) 0 1))
       (old (s14-fetch-storage-prefix :x history powerup))
       (prior (car old)) (ref (caddr old))
       (extended (append history (list (list 1 rx))))
       (new (s14-fetch-storage-prefix :x extended powerup))
       (middle (car new)) (next-ref (caddr new)))
    (implies (and (s14-ordinary-fetch-old-clock-context-p history powerup rx)
                  (equal (nth 2 (m5d-vg-cursor-view prior)) 1)
                  (equal (nfix (acl2::tp-get :age ref)) 0)
                  (s14-scalar-literal-clock-history-inputs-p :token history 1 rom initial nil (acl2::tp-reset)))
      (and (unsigned-byte-p 9 (s14-scalar-actual-word :token t middle))
           (s14-fetch-clock-token-matches-the-original-read middle next-rx
                  (acl2::tp-get :ram next-ref) (acl2::tp-get :tape next-ref)))))
  :hints (("Goal"
    :use (s14-reached-pc1-original-token-is-nine-bits
          (:instance s14-reached-ordinary-fetch-scalar-selects-the-marked-literal-cell (bank :token))
          (:instance s14-fit14-fetch-old-prefix-carries-each-defined-scalar (bank :token) (scratch-bank :x))
          (:instance s14-an-enabled-defined-native-scalar-fetch-copies-the-original-model-cell
            (bank :token) (rst 1) (rom (acl2::stories260k-fixed-rom))
            (prior (car (s14-fetch-storage-prefix :x history powerup)))
            (marks (cadddr (s14-fetch-storage-prefix :x history powerup)))
            (ram (acl2::tp-get :ram (caddr (s14-fetch-storage-prefix :x history powerup))))
            (tape (acl2::tp-get :tape (caddr (s14-fetch-storage-prefix :x history powerup)))))
          (:instance s14-old-scalar-prefix-supplies-the-dependent-embedding-token
            (edge (1+ (len history))))
          (:instance s14-fetch-old-prefix-appends-the-literal-physical-and-original-clock
            (bank :x) (pins (list 1 rx))))
    :in-theory (union-theories '(s14-ordinary-fetch-old-clock-context-p
          s14-nine-bit-token-is-unchanged-in-the-ten-bit-latch
          (:e s14-operand-fetch-banks-at-age) (:e member-equal) (:e assoc-equal)
          (:e s14-scalar-m1-width) (:e bitp) (:e equal) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-the-token-operand-latch-holds-when-its-fitted-read-is-off
  (implies (and (bitp rst) (bitp rx)
                (equal (car (s14-scalar-clock-word :token prior rst rx)) 0))
    (equal (s14-scalar-actual-word :token t (s14-public-native-high prior rst rx))
           (s14-scalar-actual-word :token t prior)))
  :hints (("Goal"
    :use ((:instance s14-all-nine-scalar-stores-and-fetch-latches-on-the-real-rising-edge
            (bank :token) (readp t)))
    :in-theory (union-theories '(s14-scalar-clock-word mv-nth (:e mv-nth) (:e zp)
          (:e assoc-equal) (:e booleanp) (:e bitp) (:e equal) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
