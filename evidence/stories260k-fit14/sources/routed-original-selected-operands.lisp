(in-package "SV")
(include-book "routed-reached-product-widths" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (in-theory (disable acl2::stories260k-fixed-rom (acl2::stories260k-fixed-rom)
                 acl2::tp-transaction acl2::m5d-computational-prefix-at-site acl2::m5d-pc-index)))
(local (defthmd s14-computation-slot-mux-exposes-the-low-bits-of-the-selected-result
 (implies (and (natp pc) (< pc 104))
   (equal (s14-routed-result-bus pc simple mac quo root)
          (cond ((s14-routed-product-kind pc) (loghead 64 mac))
                ((eq (car (nth pc *s14-pc-insns*)) :div) (loghead 64 quo))
                ((eq (car (nth pc *s14-pc-insns*)) :isqrt) (loghead 23 root))
                (t (loghead 64 simple)))))
 :hints (("Goal" :use ((:instance s14-all-104-pcs-select-the-exact-physical-output-word
                          (simple (ifix simple)) (mac (ifix mac)) (quo (ifix quo)) (root (ifix root))))
     :in-theory (e/d (s14-routed-result-bus s14-routed-result-eval)
                (svex-eval loghead ifix s14-routed-product-kind nth))
     :do-not-induct t))))
(defund s14-reached-operand-coordinate-ram (pc i j k ell pos tape)
 (acl2::m5d-computational-prefix-at-site pc (acl2::m5d-pc-index pc ell pos i j k)
                                         ell pos (acl2::stories260k-fixed-rom) tape))
(defund s14-selected-entry-decoded-op (pc i j k ell pos)
 (list (nth pc *s14-pc-insns*) (s14-entry-locals i j k ell pos)))
(local (defthm s14-running-source-coordinate-has-a-supported-program-counter
 (implies (acl2::m5d-live-coordinate-p pc age i j k ell pos limit)
    (and (natp pc) (< pc 104)))
 :hints (("Goal" :in-theory (e/d (acl2::m5d-live-coordinate-p acl2::m5d-hardware-coordinate-p)
          (acl2::m5d-pc-slot acl2::m5d-pc-dim))))
 :rule-classes nil))
(defthm s14-reached-product-with-matching-selected-issue-words-holds-the-original-transaction-at-writeback
 (let* ((rom (acl2::stories260k-fixed-rom)) (ram (s14-reached-operand-coordinate-ram pc i j k ell pos tape))
        (decoded (s14-selected-entry-decoded-op pc i j k ell pos))
        (captured (nth 3 (s14-routed-multiply-through-writeback pc (s14-genuine-multiply-issue-pins pc payload)
                               old acc previous-product mac changing))))
   (implies (and (acl2::m5d-live-coordinate-p pc age i j k ell pos limit) (s14-routed-product-kind pc)
                 (unsigned-byte-p acl2::*s14-fast-payload-width* payload)
                 (equal (s14-genuine-multiply-operands pc payload) (s14-m1-multiply-source-words decoded ram rom tape)))
        (equal (loghead 64 captured) (loghead 64 (nth 3 (acl2::tp-transaction decoded ram rom tape))))))
 :hints (("Goal" :use (s14-running-source-coordinate-has-a-supported-program-counter
    s14-every-reached-original-computational-prefix-discharges-the-fitted-product-width-domain
    s14-all-34-fitted-products-require-model-widths-on-only-eleven-sites
    (:instance s14-real-m1-multiply-transaction-value-on-the-fitted-destination-data-bus
       (ram (s14-reached-operand-coordinate-ram pc i j k ell pos tape)) (rom (acl2::stories260k-fixed-rom))
       (decoded (s14-selected-entry-decoded-op pc i j k ell pos)) (other-simple 0) (other-quotient 0) (other-root 0))
    (:instance s14-computation-slot-mux-exposes-the-low-bits-of-the-selected-result (simple 0) (quo 0) (root 0)
       (mac (nth 3 (s14-routed-multiply-through-writeback pc (s14-genuine-multiply-issue-pins pc payload) old acc previous-product mac changing)))))
   :in-theory (union-theories (theory 'minimal-theory) '(s14-product-range-template s14-reached-operand-coordinate-ram
              s14-selected-entry-decoded-op car-cons cdr-cons (:e integerp)))
   :do-not-induct t)) :rule-classes nil)
(local (defthm s14-fast-program-sites-have-the-simple-result-select
 (implies (and (natp pc) (< pc 104) (s14-simple-pc-p pc))
     (and (not (s14-routed-product-kind pc)) (not (equal (car (nth pc *s14-pc-insns*)) :isqrt))
          (not (equal (car (nth pc *s14-pc-insns*)) :div))))
 :hints (("Goal" :in-theory (e/d (s14-simple-pc-p s14-result-field) (s14-routed-product-kind nth))
            :do-not-induct t)) :rule-classes nil))
(defthm s14-reached-fast-slot-with-matching-selected-issue-words-holds-the-original-transaction-at-writeback
 (let* ((rom (acl2::stories260k-fixed-rom)) (ram (s14-reached-operand-coordinate-ram pc i j k ell pos tape))
        (decoded (s14-selected-entry-decoded-op pc i j k ell pos)))
   (implies (and (acl2::m5d-live-coordinate-p pc age i j k ell pos limit) (s14-simple-pc-p pc)
               (unsigned-byte-p acl2::*s14-fast-payload-width* payload) (s14-physical-issue-source-domain pc payload)
               (equal (s14-simple-physical-words pc payload) (s14-simple-m1-transaction-reads decoded ram rom tape)))
      (equal (loghead 64 (nth 4 (s14-simple-physical-slot pc payload initial unrelated)))
             (loghead 64 (nth 3 (acl2::tp-transaction decoded ram rom tape))))))
 :hints (("Goal" :use (s14-running-source-coordinate-has-a-supported-program-counter s14-fast-program-sites-have-the-simple-result-select
    (:instance s14-real-m1-fast-transaction-value-on-the-fitted-destination-data-bus
       (ram (s14-reached-operand-coordinate-ram pc i j k ell pos tape)) (rom (acl2::stories260k-fixed-rom))
       (decoded (s14-selected-entry-decoded-op pc i j k ell pos)) (other-mac 0) (other-quotient 0) (other-root 0))
    (:instance s14-computation-slot-mux-exposes-the-low-bits-of-the-selected-result (mac 0) (quo 0) (root 0)
       (simple (nth 4 (s14-simple-physical-slot pc payload initial unrelated)))))
  :in-theory (union-theories (theory 'minimal-theory) '(s14-selected-entry-decoded-op car-cons cdr-cons (:e integerp))) :do-not-induct t))
 :rule-classes nil)

