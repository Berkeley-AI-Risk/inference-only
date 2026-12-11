(in-package "SV")
(include-book "source-pre-head-cache-observer-controls"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-cache-write-lane"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-cache-flat-address"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(include-book "std/lists/repeat" :dir :system)
(local (include-book "std/lists/take" :dir :system))
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defun s03-cache-result-plane-words (count result)
  (if (zp count) nil
    (append (s03-cache-result-plane-words (1- count) result)
            (list (4vec-part-select (1- count) 1 result)))))

(local (defthmd s03-reading-concatenated-cache-contacts-concatenates-their-measurements
  (equal (s260-port-values (append a b) sample)
         (append (s260-port-values a sample) (s260-port-values b sample)))
  :hints (("Goal" :induct (len a)
           :in-theory (e/d (s260-port-values len binary-append) (svex-env-lookup))))))

(local (defthmd s03-the-physical-cache-field-vector-evaluates-the-prefix-then-the-last-plane
  (implies (not (zp count))
    (equal (s260-port-values (s260-bank-plane-ports count unit half (list field)) sample)
           (append (s260-port-values (s260-bank-plane-ports (1- count) unit half (list field)) sample)
                   (list (s260-pin (append (s260-plane-path unit half (1- count)) field) sample)))))
  :hints (("Goal"
           :expand ((s260-bank-plane-ports count unit half (list field)))
           :in-theory (union-theories '(s260-child-paths s260-plane-path s260-pin s260-port-values
                                        s03-reading-concatenated-cache-contacts-concatenates-their-measurements
                                        car-cons cdr-cons (:e equal) endp (:e zp) (:e consp))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-a-physical-cache-vector-of-one-value-extends-by-that-value-at-its-final-plane
  (implies (not (zp count))
    (equal (append (repeat (1- count) value) (list value))
           (repeat count value)))
  :hints (("Goal" :induct (repeat count value)
           :in-theory (enable repeat)))))

(local (defthmd s03-an-empty-cache-plane-inventory-has-an-empty-observed-field-vector
  (implies (zp count)
    (and (equal (s260-port-values (s260-bank-plane-ports count unit half fields) sample) nil)
         (equal (repeat count value) nil)))
  :hints (("Goal"
           :expand ((s260-bank-plane-ports count unit half fields) (repeat count value)
                    (s260-port-values nil sample))
           :in-theory (union-theories '((:e endp) (:e equal)) (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-the-observed-cache-plane-in-write-order-measures-its-enable-address-and-data
  (b* ((env (s03-source-edge-environment prior pins (s260-source-configuration)))
       ((mv & pre post) (s03-work-edge env))
       ((mv observed-pre &) (s03-core-effect-probe-pair env pre post))
       (unit (if (eq bank :kc) "kc_mem_bank" "vc_mem_bank"))
       (prefix (s260-plane-path unit half bit))
       ((list re ra we wa) (s03-pre-head-cache-controls bank pre))
       (result (s03-head-contact "result" pre)))
    (implies (and (member-equal bank '(:kc :vc)) (bitp half) (unsigned-byte-p 4 bit)
                  (bitp re) (bitp we) (implies (equal re 1) (unsigned-byte-p 15 ra))
                  (implies (equal we 1) (unsigned-byte-p 15 wa)))
      (and (equal (s260-pin (append prefix "CEA") observed-pre) (s03-cache-plane-half-enabled we wa half))
           (equal (s260-pin (append prefix "ADA") observed-pre) (4vec-concat 14 wa 0))
           (equal (s260-pin (append prefix "DI") observed-pre) (4vec-part-select bit 1 result)))))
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
           :do-not-induct t))))

(defthmd s03-the-cache-half-observer-reads-the-fitted-write-enable-address-and-ordered-bit-vectors
  (b* ((env (s03-source-edge-environment prior pins (s260-source-configuration)))
       ((mv & pre post) (s03-work-edge env))
       ((mv observed-pre &) (s03-core-effect-probe-pair env pre post))
       (unit (if (eq bank :kc) "kc_mem_bank" "vc_mem_bank"))
       ((list re ra we wa) (s03-pre-head-cache-controls bank pre))
       (result (s03-head-contact "result" pre)))
    (implies (and (natp count) (<= count 16)
                  (member-equal bank '(:kc :vc)) (bitp half)
                  (bitp re) (bitp we) (implies (equal re 1) (unsigned-byte-p 15 ra))
                  (implies (equal we 1) (unsigned-byte-p 15 wa)))
      (and (equal (s260-port-values (s260-bank-plane-ports count unit half '("CEA")) observed-pre)
                  (repeat count (s03-cache-plane-half-enabled we wa half)))
           (equal (s260-port-values (s260-bank-plane-ports count unit half '("ADA")) observed-pre)
                  (repeat count (4vec-concat 14 wa 0)))
           (equal (s260-port-values (s260-bank-plane-ports count unit half '("DI")) observed-pre)
                  (s03-cache-result-plane-words count result)))))
  :hints (("Goal"
           :induct (s03-cache-result-plane-words count word)
           :expand ((s03-cache-result-plane-words count
                      (s03-head-contact "result"
                       (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins (s260-source-configuration)))))))
           :in-theory (set-difference-theories
                        (union-theories '((:induction s03-cache-result-plane-words)
                                          s03-a-physical-cache-vector-of-one-value-extends-by-that-value-at-its-final-plane
                                          s03-the-physical-cache-field-vector-evaluates-the-prefix-then-the-last-plane
                                          s03-an-empty-cache-plane-inventory-has-an-empty-observed-field-vector
                                          (:e s260-bank-plane-ports) (:e s260-port-values)
                                          (:e s03-cache-result-plane-words) (:e repeat)
                                          posp natp unsigned-byte-p integer-range-p
                                          (:e expt) (:e equal) (:e zp) (:e binary-append))
                                        (theory 'minimal-theory))
                        '(mv-nth))
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/2"
           :use ((:instance s03-the-observed-cache-plane-in-write-order-measures-its-enable-address-and-data
                            (bit (1- count)))))))
