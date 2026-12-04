; Relate the joint induction state to the literal storage-prefix providers.
(in-package "SV")

(include-book "native-joint-v2-prefix-state" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-joint-storage-observer-prefix" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-fetch-reached-storage" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/append" :dir :system))

(defund s14-v2-prefix-storage-origin-p (bank powerup prefix)
  (b* (((list prior & edge phase ref marks defined & & & past) prefix)
       ((list store-prior store-phase store-ref store-marks store-defined)
        (s14-fetch-storage-prefix bank past powerup)))
    (and (true-listp past) (equal edge (+ 1 (len past)))
         (equal prior store-prior) (equal phase store-phase)
         (equal ref store-ref) (equal marks store-marks) (equal defined store-defined))))

(defund s14-v2-prefix-tested-scratch-clocks-p (powerup prefix)
  (let ((past (caddr (cddddr (cddddr prefix)))))
    (s14-scratch-service-history-inputs past 1 (acl2::stories260k-fixed-rom)
      (s14-public-native-high (s14-native-cold powerup) 0 1) (acl2::tp-reset))))

(defthmd s14-v2-prefix-after-reset-starts-the-literal-storage-history
  (and (s14-v2-prefix-storage-origin-p bank powerup (s14-v2-prefix-after-compulsory-reset powerup))
       (s14-v2-prefix-tested-scratch-clocks-p powerup (s14-v2-prefix-after-compulsory-reset powerup)))
  :hints (("Goal"
    :in-theory (union-theories '(s14-v2-prefix-storage-origin-p s14-v2-prefix-tested-scratch-clocks-p
          s14-v2-prefix-after-compulsory-reset s14-fetch-storage-prefix
          s14-joint-defined-scratch-prefix s14-scratch-service-history-inputs
          (:e endp) (:e len) (:e true-listp) (:e binary-+) (:e equal) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(local
 (defthmd s14-one-new-pin-increments-the-recorded-edge
   (equal (+ 1 (len (append past (list pins)))) (+ 1 (+ 1 (len past))))))

(defthmd s14-v2-prefix-clock-retains-the-exact-reached-scratch-history
  (b* (((list prior & & & ref & & & & & &) prefix)
       (rom (acl2::stories260k-fixed-rom))
       (next (s14-v2-prefix-clock bank pins rom prefix)))
    (implies (and (s14-v2-prefix-storage-origin-p bank powerup prefix)
                  (s14-v2-prefix-tested-scratch-clocks-p powerup prefix)
                  (s14-service-numerical-clock-inputs pins rom prior ref)
                  (s14-scratch-service-data-p pins rom prior ref))
      (and (s14-v2-prefix-storage-origin-p bank powerup next)
           (s14-v2-prefix-tested-scratch-clocks-p powerup next))))
  :hints (("Goal"
    :use ((:instance s14-scratch-prefix-fold-appends-an-exact-pin-suffix
             (history (caddr (cddddr (cddddr prefix)))) (suffix (list pins)) (edge 1)
             (rom (acl2::stories260k-fixed-rom))
             (prior (s14-public-native-high (s14-native-cold powerup) 0 1))
             (phase nil) (ref (acl2::tp-reset)) (marks nil) (defined nil))
          (:instance s14-scratch-clock-inputs-append-at-the-actual-storage-endpoint
             (history (caddr (cddddr (cddddr prefix)))) (suffix (list pins)) (edge 1)
             (rom (acl2::stories260k-fixed-rom))
             (prior (s14-public-native-high (s14-native-cold powerup) 0 1))
             (phase nil) (ref (acl2::tp-reset)) (marks nil) (defined nil))
          (:instance s14-sampled-uart-registers-and-post-snapshot-are-physical
             (prior (car prefix)) (sample pins)))
    :in-theory (union-theories '(s14-v2-prefix-storage-origin-p s14-v2-prefix-tested-scratch-clocks-p
          s14-v2-prefix-clock s14-one-new-pin-increments-the-recorded-edge
          s14-fetch-storage-prefix s14-joint-defined-scratch-prefix s14-scratch-service-history-inputs
          acl2::true-listp-of-append acl2::commutativity-of-+
          (:e endp) (:e true-listp) (:e natp) (:e equal) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
