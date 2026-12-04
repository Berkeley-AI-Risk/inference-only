; An actual measured fetch or store mask supplies the fitted scratch port
; constraints used by the storage refinement.
(in-package "SV")

(include-book "native-scratch-scheduled-port-masks" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-scratch-enabled-port-contract" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(defund s14-sampled-scratch-clock-mask (prior rx)
  (s14-sampled-storage-strobes acl2::*s14-native-event-lanes*
    (s14-public-native-pre prior 1 rx)))

(local
 (defthmd s14-scratch-zero-read-offset-preserves-the-lane-number
   (equal (+ 0 (* 2 i)) (* 2 i))))

(defthmd s14-sampled-scratch-clock-mask-sets-the-real-ordinary-enable-bits
  (let ((mask (s14-sampled-scratch-clock-mask prior rx)))
    (implies (and (assoc-eq bank acl2::*s14-scratch-layout*) (natp mask))
      (and (equal (s14-scratch-sampled-read-enable bank prior rx)
                  (if (logbitp (s14-scheduled-scratch-strobe-bit bank nil) mask) 1 0))
           (equal (s14-scratch-write-physical-enable bank prior rx)
                  (if (logbitp (s14-scheduled-scratch-strobe-bit bank t) mask) 1 0)))))
  :hints (("Goal"
    :use (s14-native-ordinary-strobes-are-exactly-the-reported-94-bit-mask-bits)
    :in-theory (union-theories '(s14-sampled-scratch-clock-mask s14-scheduled-scratch-strobe-bit
                s14-public-native-pre s14-native-observed-rise s14-half-clock-has-pair-shape
                logbit acl2::bool->bit s14-scratch-zero-read-offset-preserves-the-lane-number mv-nth (:e mv-nth) (:e zp) (:e binary-+) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(local
 (defthmd s14-scratch-logapp-preserves-a-natural-high-part
   (implies (natp high) (natp (logapp width low high)))
   :hints (("Goal" :in-theory (enable logapp natp)))))

(local
 (defthmd s14-scratch-fetch-amount-is-natural
   (natp (s14-effect-fetch-amount pc age layer bank idx))
   :hints (("Goal"
     :in-theory (union-theories '(s14-effect-fetch-amount s14-service-instruction-read-mask
           s14-scratch-logapp-preserves-a-natural-high-part (:e natp))
        (theory 'minimal-theory))))))

(local
 (defthmd s14-fitted-fetch-mask-is-a-natural-number
   (natp (s14-fetch-table-mask site layer))
   :hints (("Goal"
     :in-theory (union-theories '(s14-fetch-table-mask s14-scratch-fetch-amount-is-natural)
        (theory 'minimal-theory))))))

(defthmd s14-actual-scheduled-fetch-mask-types-the-scratch-ports-and-disables-all-their-writes
  (let* ((ins (s14-scratch-board-instruction prior rx))
         (layout (assoc-eq bank acl2::*s14-scratch-layout*))
         (src (s14-scheduled-scratch-argument bank (cddr ins))))
    (implies (and layout (s14-scratch-board-address-domain prior rx)
                  (member-equal site *s14-effect-fetch-sites*) (or (equal layer 0) (equal layer 4))
                  (equal (car site) (nth 0 (s14-scratch-board-coordinate prior rx)))
                  (equal (s14-sampled-scratch-clock-mask prior rx) (s14-fetch-table-mask site layer)))
      (and (equal (s14-scratch-write-physical-enable bank prior rx) 0)
           (s14-scratch-port-typedp (caddr layout) (s14-scratch-word-port bank prior rx))
           (implies (equal (s14-scratch-sampled-read-enable bank prior rx) 1)
             (and (equal (car src) bank) (member-equal src (cddr ins)))))))
  :hints (("Goal"
    :use (s14-fitted-fetch-mask-is-a-natural-number
          s14-sampled-scratch-clock-mask-sets-the-real-ordinary-enable-bits
          s14-fitted-fetch-mask-selects-only-scratch-banks-named-by-original-operands
          (:instance s14-fitted-scratch-port-is-typed-when-the-sampled-enables-name-original-arguments
            (source (s14-scheduled-scratch-argument bank (cddr (s14-scratch-board-instruction prior rx))))))
    :in-theory (union-theories '(s14-scratch-board-instruction bitp (:e bitp) (:e equal))
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(local
 (defthmd s14-fitted-store-one-hot-is-a-natural-number
   (natp (s14-effect-store-one-hot idx))
   :hints (("Goal" :in-theory (enable s14-effect-store-one-hot ash natp)))))

(defthmd s14-actual-scheduled-store-mask-types-the-scratch-ports-and-selects-its-original-destination
  (let* ((ins (s14-scratch-board-instruction prior rx))
         (layout (assoc-eq bank acl2::*s14-scratch-layout*))
         (dst (cadr ins))
         (mask (s14-effect-store-one-hot (nth (if upperp 2 1) (s14-effect-store-site pc)))))
    (implies (and layout (s14-scratch-board-address-domain prior rx)
                  (member-equal pc (reverse (s14-native-enable-site-range 104))) (booleanp upperp)
                  (equal pc (nth 0 (s14-scratch-board-coordinate prior rx)))
                  (equal (s14-sampled-scratch-clock-mask prior rx) mask))
      (and (equal (s14-scratch-sampled-read-enable bank prior rx) 0)
           (equal (s14-scratch-write-physical-enable bank prior rx)
                  (if (and dst (equal (car dst) bank)) 1 0))
           (s14-scratch-port-typedp (caddr layout) (s14-scratch-word-port bank prior rx)))))
  :hints (("Goal"
    :use ((:instance s14-fitted-store-one-hot-is-a-natural-number
             (idx (nth (if upperp 2 1) (s14-effect-store-site pc))))
          s14-sampled-scratch-clock-mask-sets-the-real-ordinary-enable-bits
          s14-fitted-store-mask-selects-the-original-scratch-destination
          (:instance s14-fitted-scratch-port-is-typed-when-the-sampled-enables-name-original-arguments
            (source nil)))
    :in-theory (union-theories '(s14-scratch-board-instruction bitp (:e bitp) (:e equal))
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-a-zero-storage-mask-types-the-idle-scratch-ports
  (let ((layout (assoc-eq bank acl2::*s14-scratch-layout*)))
    (implies (and layout (equal (s14-sampled-scratch-clock-mask prior rx) 0))
      (and (equal (s14-scratch-sampled-read-enable bank prior rx) 0)
           (equal (s14-scratch-write-physical-enable bank prior rx) 0)
           (s14-scratch-port-typedp (caddr layout) (s14-scratch-word-port bank prior rx)))))
  :hints (("Goal"
    :use s14-sampled-scratch-clock-mask-sets-the-real-ordinary-enable-bits
    :in-theory (union-theories '(s14-scratch-port-typedp s14-scratch-word-port
        bitops::logbitp-n-0 bitp (:e bitp) (:e natp) (:e equal) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
