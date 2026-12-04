; The actual fitted D inputs of all ordinary scalar cells are the low
; contacts of the shared result bus, at their original physical widths.
(in-package "SV")

(include-book "native-joint-scalar-strobes" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-scratch-write-result" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-effect-phase-eval" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/sv/svex/rsh-concat" :dir :system))
(local (include-book "arithmetic/top-with-meta" :dir :system))

(local
 (defthmd s14-one-low-contact-and-a-concatenated-word-keep-the-low-width
   (implies (natp n)
     (equal (4vec-concat 1 lo (4vec-concat n word high))
            (4vec-concat (1+ n) (4vec-concat 1 lo word) high)))
   :hints (("Goal"
     :use ((:instance 4vec-concat-associative
               (w1 (1+ n)) (w2 1) (a lo) (b word) (c high)))
     :in-theory (e/d (2vec-p 2vec->val 2vec 4vec 4vec->upper 4vec->lower
                      4vec-concat-of-0)
                     (4vec-concat))
     :do-not-induct t))))

(local
 (defthm s14-sampled-scalar-wires-return-a-four-vector
   (4vec-p (s14-winner-sampled-bus pins snap))
   :hints (("Goal" :in-theory (e/d (s14-winner-sampled-bus) (4vec-concat))))))

(local
 (defthmd s14-scalar-pin-list-concatenation-carries-the-low-lanes
   (equal (s14-winner-sampled-bus (append left right) snap)
          (4vec-concat (len left) (s14-winner-sampled-bus left snap)
                       (s14-winner-sampled-bus right snap)))
   :hints (("Goal" :induct (len left)
     :in-theory (e/d (s14-winner-sampled-bus
          s14-one-low-contact-and-a-concatenated-word-keep-the-low-width 4vec-concat-of-0)
        (4vec-concat svex-env-lookup))))))

(local
 (defthm s14-result-contact-list-length-is-the-physical-width
   (equal (len (s14-scratch-address-names "result" n)) (nfix n))
   :hints (("Goal" :induct (s14-scratch-address-names "result" n)
     :in-theory (e/d (s14-scratch-address-names) (m5d-kv-contact-bit))))))

(local
 (defthmd s14-sampled-scalar-result-contact-list-is-the-fitted-result-projection
   (equal (s14-winner-sampled-bus (s14-scratch-address-names "result" n) snap)
          (s14-native-store-result-projection n snap))
   :hints (("Goal" :induct (s14-scratch-address-names "result" n)
     :in-theory (e/d (s14-scratch-address-names s14-native-store-result-projection
           s14-winner-sampled-bus s14-scalar-pin-list-concatenation-carries-the-low-lanes)
       (4vec-concat m5d-kv-contact-bit svex-env-lookup))))))

(local
 (defthmd s14-each-physical-scalar-d-port-is-the-low-result-contact-list
   (let ((width (s14-scalar-m1-width bank)) (row (s14-scalar-native-lane bank)))
     (implies (assoc-eq bank *s14-physical-scalar-registers*)
       (and (natp width) (<= width 64)
            (equal (nth 7 row) (s14-scratch-address-names "result" width)))))
   :hints (("Goal"
     :in-theory (union-theories '(assoc-equal (:e s14-scalar-m1-width) (:e s14-scalar-native-lane)
          (:e s14-scratch-address-names) (:e natp) (:e <) (:e nth) (:e consp)
          (:e car) (:e cdr) (:e equal) car-cons cdr-cons)
       (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-the-real-scalar-store-word-is-the-low-width-of-the-common-result-bus
  (let* ((width (s14-scalar-m1-width bank))
         (pre (s14-public-native-pre prior rst rx)))
    (implies (assoc-eq bank *s14-physical-scalar-registers*)
      (equal (caddr (s14-scalar-clock-word bank prior rst rx))
             (4vec-concat width (s14-native-store-result-projection 64 pre) 0))))
  :hints (("Goal"
    :use (s14-each-physical-scalar-d-port-is-the-low-result-contact-list
          s14-event-routed-one-pre
          (:instance s14-sampled-scalar-result-contact-list-is-the-fitted-result-projection
            (n (s14-scalar-m1-width bank)) (snap (s14-public-native-pre prior rst rx)))
          (:instance s14-slicing-the-selected-native-result-preserves-the-low-bits-of-every-real-width
            (w (s14-scalar-m1-width bank)) (n 64) (snapshot (s14-public-native-pre prior rst rx))))
    :in-theory (union-theories '(s14-scalar-clock-word car-cons cdr-cons (:e natp) (:e equal))
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
