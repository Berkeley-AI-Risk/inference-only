(in-package "SV")
(include-book "source-pre-head-cache-observer-controls"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-cache-flat-address"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(include-book "std/lists/repeat" :dir :system)
(local (include-book "std/lists/take" :dir :system))
(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthmd s03-measuring-an-appended-cache-port-list-appends-the-measurements
  (equal (s260-port-values (append left right) sample)
         (append (s260-port-values left sample) (s260-port-values right sample)))
  :hints (("Goal" :induct (len left)
           :in-theory (e/d (s260-port-values len binary-append) (svex-env-lookup))))))

(defthmd s03-an-ascending-cache-field-vector-appends-the-new-highest-plane
  (implies (not (zp count))
    (equal (s260-port-values (s260-bank-plane-ports count unit half (list field)) sample)
           (append (s260-port-values (s260-bank-plane-ports (1- count) unit half (list field)) sample)
                   (list (s260-pin (append (s260-plane-path unit half (1- count)) field) sample)))))
  :hints (("Goal"
           :expand ((s260-bank-plane-ports count unit half (list field)))
           :in-theory (union-theories '(s260-child-paths s260-plane-path s260-port-values s260-pin
                                        s03-measuring-an-appended-cache-port-list-appends-the-measurements
                                        car-cons cdr-cons (:e equal) endp (:e zp) (:e consp))
                                      (theory 'minimal-theory))
           :do-not-induct t)))

(defthmd s03-no-cache-planes-means-no-measured-fields
  (implies (zp count)
    (equal (s260-port-values (s260-bank-plane-ports count unit half fields) sample) nil))
  :hints (("Goal"
           :expand ((s260-bank-plane-ports count unit half fields) (s260-port-values nil sample))
           :in-theory (union-theories '((:e endp) (:e equal)) (theory 'minimal-theory))
           :do-not-induct t)))

(local (defthmd s03-the-repeated-cache-read-field-extends-by-its-final-copy
  (implies (not (zp count))
    (equal (append (repeat (1- count) value) (list value)) (repeat count value)))
  :hints (("Goal" :induct (repeat count value) :in-theory (enable repeat)))))

(local (defthmd s03-repeating-a-cache-read-field-zero-times-gives-an-empty-list
  (implies (zp count) (equal (repeat count value) nil))
  :hints (("Goal" :expand ((repeat count value))
           :in-theory (theory 'minimal-theory) :do-not-induct t))))

(defthmd s03-each-observed-cache-plane-samples-the-read-enable-and-low-address-of-its-half
  (b* ((env (s03-source-edge-environment prior pins (s260-source-configuration)))
       ((mv & pre post) (s03-work-edge env))
       ((mv observed-pre &) (s03-core-effect-probe-pair env pre post))
       (unit (if (eq bank :kc) "kc_mem_bank" "vc_mem_bank"))
       (prefix (s260-plane-path unit half bit))
       ((list re ra we wa) (s03-pre-head-cache-controls bank pre)))
    (implies (and (member-equal bank '(:kc :vc)) (bitp half) (unsigned-byte-p 4 bit)
                  (bitp re) (bitp we) (implies (equal re 1) (unsigned-byte-p 15 ra))
                  (implies (equal we 1) (unsigned-byte-p 15 wa)))
      (and (equal (s260-pin (append prefix "CEB") observed-pre) (s03-cache-plane-half-enabled re ra half))
           (equal (s260-pin (append prefix "ADB") observed-pre) (4vec-concat 14 ra 0)))))
  :hints (("Goal"
           :use (s03-a-binary-half-and-defined-bit-name-a-released-cache-plane
                 (:instance s03-the-observed-physical-cache-input-bus-selects-the-core-address-half-and-write-bit
                            (prefix (s03-cache-indexed-plane bank half bit))))
           :in-theory (set-difference-theories
                        (union-theories '(s03-cache-indexed-plane s03-cache-plane-is-key-p s260-plane-path
                                          s03-cache-plane-observed-bus-paths s260-child-paths
                                          s260-port-values s260-pin take len nth member-equal
                                          car-cons cdr-cons cons-equal (:e equal) (:e endp) (:e zp)
                                          (:e binary-+) (:e <) (:e consp) (:e cons))
                                        (theory 'minimal-theory))
                        '(mv-nth))
           :do-not '(preprocess)
           :do-not-induct t)))

(defthmd s03-the-cache-half-observer-reads-the-fitted-read-enable-and-address-vectors
  (b* ((env (s03-source-edge-environment prior pins (s260-source-configuration)))
       ((mv & pre post) (s03-work-edge env))
       ((mv observed-pre &) (s03-core-effect-probe-pair env pre post))
       (unit (if (eq bank :kc) "kc_mem_bank" "vc_mem_bank"))
       ((list re ra we wa) (s03-pre-head-cache-controls bank pre)))
    (implies (and (natp count) (<= count 16)
                  (member-equal bank '(:kc :vc)) (bitp half) (bitp re) (bitp we)
                  (implies (equal re 1) (unsigned-byte-p 15 ra))
                  (implies (equal we 1) (unsigned-byte-p 15 wa)))
      (and (equal (s260-port-values (s260-bank-plane-ports count unit half '("CEB")) observed-pre)
                  (repeat count (s03-cache-plane-half-enabled re ra half)))
           (equal (s260-port-values (s260-bank-plane-ports count unit half '("ADB")) observed-pre)
                  (repeat count (4vec-concat 14 ra 0))))))
  :hints (("Goal"
           :induct (repeat count value)
           :in-theory (set-difference-theories
                        (union-theories '((:induction repeat)
                                          s03-an-ascending-cache-field-vector-appends-the-new-highest-plane
                                          s03-the-repeated-cache-read-field-extends-by-its-final-copy
                                          s03-repeating-a-cache-read-field-zero-times-gives-an-empty-list
                                          s03-no-cache-planes-means-no-measured-fields
                                          posp natp unsigned-byte-p integer-range-p
                                          (:e expt) (:e equal) (:e zp) (:e binary-append))
                                        (theory 'minimal-theory))
                        '(mv-nth))
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/2"
           :use ((:instance s03-each-observed-cache-plane-samples-the-read-enable-and-low-address-of-its-half
                            (bit (1- count)))))))
