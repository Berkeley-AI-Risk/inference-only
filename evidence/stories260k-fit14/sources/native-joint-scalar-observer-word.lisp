; Interpret the actual fitted scalar FETCH observer word with its physical
; signed width, from the same contacts as the selected operand latch.
(in-package "SV")

(include-book "native-joint-scalar-observer" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/sv/svex/rsh-concat" :dir :system))

(local
 (defun s14-scalar-observed-operand-wires (bank n)
   (if (zp n)
       nil
     (append (s14-scalar-observed-operand-wires bank (1- n))
             (list (s14-scalar-fitted-operand-pin bank (1- n)))))))

(local
 (defthm s14-scalar-observed-operand-wire-count
   (equal (len (s14-scalar-observed-operand-wires bank n)) (nfix n))
   :hints (("Goal" :induct (s14-scalar-observed-operand-wires bank n)
     :in-theory (e/d (s14-scalar-observed-operand-wires) (s14-scalar-fitted-operand-pin))))))

(local
 (defthmd s14-each-scalar-observer-signed-row-uses-its-whole-physical-latch
   (let* ((lane (s14-scalar-native-lane bank)) (n (s14-scalar-m1-width bank)))
     (implies (assoc-eq bank *s14-physical-scalar-registers*)
       (and (natp n)
            (equal (nth 6 lane) (s14-scalar-observed-operand-wires bank n))
            (equal (nth 8 lane) 1))))
   :hints (("Goal"
     :in-theory (union-theories '(assoc-equal (:e s14-scalar-native-lane) (:e s14-scalar-m1-width)
          (:e s14-scalar-observed-operand-wires) (:e natp) (:e nth) (:e equal)
          (:e car) (:e cdr) (:e consp) car-cons cdr-cons)
       (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-a-single-scalar-operand-pin-has-the-fitted-width
   (let ((wire (s14-scalar-fitted-operand-pin bank bit))
         (post (s14-public-native-post prior 1 rx)))
     (implies (and (assoc-eq bank *s14-physical-scalar-registers*) (bitp rx)
                   (natp bit) (< bit (s14-scalar-m1-width bank)))
       (s14-fetch-one-bit-pins (list wire) post)))
   :hints (("Goal"
     :use (s14-each-fitted-scalar-observer-pin-reads-the-real-successor-operand-bit)
     :in-theory (e/d (s14-fetch-one-bit-pins s14-fetch-slice-of-slice-is-one-bit)
                    (4vec-concat 4vec-rsh svex-env-lookup s14-public-native-post s14-public-native-high))
     :do-not '(preprocess) :do-not-induct t))))

(local (in-theory (disable s14-fetch-one-bit-pins s14-fetch-pin-vector)))

(local
 (defthmd s14-scalar-observed-operand-packs-the-real-fitted-word
   (let* ((wires (s14-scalar-observed-operand-wires bank n))
          (post (s14-public-native-post prior 1 rx))
          (next (s14-public-native-high prior 1 rx))
          (raw (svex-env-lookup (s14-public-register-key (s14-scalar-fitted-operand-path bank)) next)))
     (implies (and (assoc-eq bank *s14-physical-scalar-registers*) (bitp rx)
                   (natp n) (<= n (s14-scalar-m1-width bank)))
       (and (s14-fetch-one-bit-pins wires post)
            (equal (s14-fetch-pin-vector wires post) (4vec-concat n raw 0)))))
   :hints (("Goal" :induct (s14-scalar-observed-operand-wires bank n)
     :in-theory (e/d (s14-scalar-observed-operand-wires s14-scalar-observed-operand-wire-count
           s14-fetch-vector-appends-the-next-physical-bit s14-fetch-one-bit-pin-widths-compose
           s14-fetch-cut-at-the-next-bit s14-fetch-slice-of-slice-is-one-bit 4vec-concat-of-0)
         (4vec-concat 4vec-rsh svex-env-lookup s14-public-native-post s14-public-native-high)))
    ("Subgoal *1/1"
     :expand ((s14-fetch-one-bit-pins nil (s14-public-native-post prior 1 rx))
              (s14-fetch-pin-vector nil (s14-public-native-post prior 1 rx))))
    ("Subgoal *1/2"
     :use ((:instance s14-each-fitted-scalar-observer-pin-reads-the-real-successor-operand-bit
              (bit (1- n)))
           (:instance s14-a-single-scalar-operand-pin-has-the-fitted-width (bit (1- n))))))))

(defthmd s14-known-fitted-scalar-operand-is-the-exact-signed-observer-read-word
  (let* ((lane (s14-scalar-native-lane bank))
         (w (s14-scalar-m1-width bank))
         (post (s14-public-native-post prior 1 rx))
         (word (s14-scalar-actual-word bank t (s14-public-native-high prior 1 rx))))
    (implies (and (assoc-eq bank *s14-physical-scalar-registers*) (bitp rx) (natp word))
      (equal (s14-lane-word lane nil post) (logext w word))))
  :hints (("Goal"
    :use (s14-each-scalar-observer-signed-row-uses-its-whole-physical-latch
          s14-fetch-before-and-after-are-native-contact-environments
          (:instance s14-scalar-observed-operand-packs-the-real-fitted-word
            (n (s14-scalar-m1-width bank)))
          (:instance s14-fetch-probe-reports-the-known-physical-vector
            (wires (nth 6 (s14-scalar-native-lane bank)))
            (snapshot (s14-public-native-post prior 1 rx))))
    :in-theory (union-theories '(s14-lane-word s14-scalar-actual-word s14-scalar-native-part
          s14-scalar-fitted-operand-path s14-scalar-m1-width
          (:e equal) (:e natp) (:e car) (:e cdr) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
