; Connect each fitted signed scalar FETCH row to its original initialized word.
(in-package "SV")

(include-book "native-joint-scalar-observer-word" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-scalar-m1-frame" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(defthmd s14-fitted-scalar-fetch-address-is-the-original-singleton-bank
  (implies (assoc-eq bank *s14-physical-scalar-registers*)
    (equal (s14-lane-address (s14-scalar-native-lane bank) nil pre) (list bank)))
  :hints (("Goal"
    :in-theory (union-theories '(assoc-equal s14-lane-address s14-probe-address
          s14-probe-word member-equal endp (:e s14-scalar-native-lane) (:e nth)
          (:e equal) (:e nfix) (:e natp) (:e binary-+) (:e endp) (:e consp)
          car-cons cdr-cons)
      (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(local
 (defthmd s14-a-typed-scalar-cell-fits-the-real-unsigned-word-and-signed-decoding
   (implies (and (posp width) (signed-byte-p width value))
     (and (natp (loghead width value))
          (equal (logext width (loghead width value)) value)))
   :hints (("Goal"
     :use ((:instance bitops::unsigned-byte-p-of-loghead
               (bitops::size width) (bitops::size1 width) (bitops::i value))
           (:instance bitops::cancel-loghead-under-logext
               (bitops::m width) (bitops::n width) (bitops::x value)))
     :in-theory (e/d (unsigned-byte-p acl2::logext-identity)
                  (loghead logext bitops::unsigned-byte-p-of-loghead
                   bitops::cancel-loghead-under-logext))))))

(local
 (defthmd s14-each-original-fitted-scalar-width-is-positive
   (implies (assoc-eq bank *s14-physical-scalar-registers*)
     (posp (s14-scalar-m1-width bank)))
   :hints (("Goal"
     :in-theory (union-theories '(assoc-equal (:e s14-scalar-m1-width) (:e posp))
       (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-an-enabled-fitted-scalar-fetch-reports-the-original-address-and-signed-word
  (let* ((lane (s14-scalar-native-lane bank))
         (word (acl2::tp-read (list bank) ram rom tape)))
    (implies (and (assoc-eq bank *s14-physical-scalar-registers*)
                  (bitp rx)
                  (equal (car (s14-scalar-clock-word bank prior 1 rx)) 1)
                  (s14-native-defined-scalar-agrees bank marks prior ram rom tape)
                  (acl2::s14-word-defined (list bank) marks)
                  (signed-byte-p (s14-scalar-m1-width bank) word))
      (and (equal (s14-lane-address lane nil (s14-public-native-pre prior 1 rx)) (list bank))
           (equal (s14-lane-word lane nil (s14-public-native-post prior 1 rx)) word))))
  :hints (("Goal"
    :use ((:instance s14-an-enabled-defined-native-scalar-fetch-copies-the-original-model-cell
            (rst 1))
          s14-known-fitted-scalar-operand-is-the-exact-signed-observer-read-word
          s14-each-original-fitted-scalar-width-is-positive
          (:instance s14-fitted-scalar-fetch-address-is-the-original-singleton-bank
            (pre (s14-public-native-pre prior 1 rx)))
          (:instance s14-a-typed-scalar-cell-fits-the-real-unsigned-word-and-signed-decoding
            (width (s14-scalar-m1-width bank))
            (value (acl2::tp-read (list bank) ram rom tape))))
    :in-theory (union-theories '((:e bitp)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
