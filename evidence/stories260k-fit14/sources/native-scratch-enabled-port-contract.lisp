; A real scratch RAM clock only needs an address on a selected port.
; The input data is the low part of the already measured native result bus.
(in-package "SV")

(include-book "native-scratch-write-result" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))
(local (include-book "ihs/logops-lemmas" :dir :system))

(local
 (defthmd s14-scratch-program-address-retains-the-original-bank
   (equal (car (s14-scratch-instruction-address arg prior rx)) (car arg))
   :hints (("Goal"
     :in-theory (union-theories '(s14-scratch-instruction-address acl2::tp-address
                    car-cons cdr-cons (:e car) (:e cdr) (:e equal))
        (theory 'minimal-theory))))))

(defthmd s14-selected-original-scratch-argument-supplies-an-in-bounds-physical-port-address
  (let* ((ins (s14-scratch-board-instruction prior rx))
         (layout (assoc-eq bank acl2::*s14-scratch-layout*))
         (key (s14-scratch-instruction-address arg prior rx))
         (port-address (s14-scratch-logical-port-address bank wr prior rx)))
    (implies (and layout (equal (car arg) bank) (booleanp wr)
                  (s14-scratch-board-address-domain prior rx)
                  (if wr (equal arg (cadr ins)) (member-equal arg (cddr ins))))
      (and (s14-scratch-address-keyp key)
           (equal port-address (s14-flat-address key))
           (s14-scratch-logical-rowp (caddr layout) port-address))))
  :hints (("Goal"
    :use (s14-every-ordinary-live-board-operand-has-its-original-m1-key
          s14-the-real-word-memory-port-at-every-original-m1-operand-has-its-m1-address
          s14-scratch-program-address-retains-the-original-bank)
    :in-theory (union-theories '(s14-scratch-address-keyp car-cons cdr-cons
                   (:e car) (:e cdr) (:e equal))
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-fitted-scratch-port-is-typed-when-the-sampled-enables-name-original-arguments
  (let* ((ins (s14-scratch-board-instruction prior rx))
         (layout (assoc-eq bank acl2::*s14-scratch-layout*))
         (dst (cadr ins))
         (write-enable (s14-scratch-write-physical-enable bank prior rx))
         (read-enable (s14-scratch-sampled-read-enable bank prior rx)))
    (implies (and layout (s14-scratch-board-address-domain prior rx)
                  (bitp write-enable) (bitp read-enable)
                  (implies (equal write-enable 1) (equal (car dst) bank))
                  (implies (equal read-enable 1)
                    (and (equal (car source) bank) (member-equal source (cddr ins)))))
      (s14-scratch-port-typedp (caddr layout) (s14-scratch-word-port bank prior rx))))
  :hints (("Goal"
    :use ((:instance s14-selected-original-scratch-argument-supplies-an-in-bounds-physical-port-address
             (wr t) (arg (cadr (s14-scratch-board-instruction prior rx))))
          (:instance s14-selected-original-scratch-argument-supplies-an-in-bounds-physical-port-address
             (wr nil) (arg source)))
    :in-theory (union-theories '(s14-scratch-port-typedp s14-scratch-word-port
                    bitp (:e booleanp) car-cons cdr-cons (:e equal))
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(local
 (defthmd s14-scratch-declared-store-width-fits-the-arithmetic-result
   (implies (assoc-eq bank acl2::*s14-scratch-layout*)
     (and (natp (cadddr (assoc-eq bank acl2::*s14-scratch-layout*)))
          (<= (cadddr (assoc-eq bank acl2::*s14-scratch-layout*)) 64)))
   :hints (("Goal"
     :in-theory (union-theories '(assoc-equal car-cons cdr-cons
                  (:e car) (:e cdr) (:e consp) (:e equal) (:e <) (:e natp))
         (theory 'minimal-theory))))))

(local
 (defthmd s14-low-scratch-store-of-an-integer-is-its-loghead
   (implies (and (natp width) (integerp value))
     (equal (4vec-concat width value 0) (loghead width value)))
   :hints (("Goal"
     :in-theory (e/d (4vec-concat 4vec 4vec->upper 4vec->lower
                       2vec-p 2vec->val bitops::logapp-of-j-0)
                    (loghead))))))

(defthmd s14-fitted-scratch-write-is-approved-from-the-matching-enable-and-original-result
  (let* ((arg (cadr (s14-scratch-board-instruction prior rx)))
         (key (s14-scratch-instruction-address arg prior rx))
         (bus (s14-native-store-result-projection 64
                (mv-nth 1 (s14-native-half-clock prior 0 1 rx nil)))))
    (implies (and (assoc-eq bank acl2::*s14-scratch-layout*)
                  (s14-scratch-board-address-domain prior rx)
                  (or (not writing) (true-listp key))
                  (equal (s14-scratch-write-physical-enable bank prior rx)
                         (if (and writing (equal (car key) bank)) 1 0))
                  (implies (and writing (equal (car key) bank))
                    (equal bus (loghead 64 value))))
      (s14-scratch-approved-write bank writing key value
        (s14-scratch-word-port bank prior rx))))
  :hints (("Goal"
    :use (s14-scratch-declared-store-width-fits-the-arithmetic-result
          (:instance s14-scratch-program-address-retains-the-original-bank
             (arg (cadr (s14-scratch-board-instruction prior rx))))
          (:instance s14-selected-original-scratch-argument-supplies-an-in-bounds-physical-port-address
             (wr t) (arg (cadr (s14-scratch-board-instruction prior rx))))
          s14-all-528-ordinary-scratch-inputs-carry-the-low-bits-of-one-native-64-bit-writeback)
    :in-theory (union-theories '(s14-scratch-approved-write s14-scratch-active-destination
                   s14-scratch-word-port nth car-cons cdr-cons
                   s14-low-scratch-store-of-an-integer-is-its-loghead
                   bitops::loghead-of-loghead-1 acl2::loghead-of-ifix
                   acl2::nfix-when-natp (:t loghead) (:e nfix) (:e booleanp)
                   (:e equal) (:e zp) (:e binary-+) (:e <))
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
