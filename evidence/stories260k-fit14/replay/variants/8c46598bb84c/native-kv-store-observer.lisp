; The V2 K/V store rows use the same fitted write-address bus as the RAM.
(in-package "SV")

(include-book "native-effect-tape-direct" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-joint-cache-ports" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "ihs/quotient-remainder-lemmas" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(defund s14-kv-store-observer-row (v bank)
  (nth (+ (if v 25 23) (nfix bank)) acl2::*s14-native-event-lanes*))

(local
 (defund s14-kv-store-address-observer-bus (v)
   (nth 5 (s14-kv-store-observer-row v 0))))

(local
 (defund s14-kv-store-address-observer-miter (v)
   (s14-public-bit-difference
     (s14-effect-word-expression (s14-kv-store-address-observer-bus v))
     (m5d-kv-captured-address v))))

(local
 (defund s14-kv-store-address-observer-mask (v)
   (m5d-vg-masks (svexlist-variable-mask-alist
                   (list (s14-kv-store-address-observer-miter v))))))

(local
 (make-event
  (value
   `(defconst *s14-kv-store-address-observer-proofs*
      ',(list (s14-public-proof-for-difference
                (s14-kv-store-address-observer-miter nil)
                (s14-kv-store-address-observer-mask nil))
              (s14-public-proof-for-difference
                (s14-kv-store-address-observer-miter t)
                (s14-kv-store-address-observer-mask t)))))))

(local
 (defthmd s14-kv-store-observer-bus-agrees-under-its-checked-mask
   (let ((env (s14-public-native-base 1 rx prior)))
     (implies (and (booleanp v)
                   (svex-env-boolmasks-ok env (s14-kv-store-address-observer-mask v)))
       (equal (svex-eval (s14-effect-word-expression (s14-kv-store-address-observer-bus v)) env)
              (m5d-kv-fitted-address v prior rx))))
   :hints (("Goal"
     :cases ((equal v t))
     :use ((:instance s14-public-verified-outputs-agree
             (lhs (s14-effect-word-expression (s14-kv-store-address-observer-bus v)))
             (rhs (m5d-kv-captured-address v))
             (env (s14-public-native-base 1 rx prior))
             (masks (s14-kv-store-address-observer-mask v))
             (proof (nth (if v 1 0) *s14-kv-store-address-observer-proofs*))))
     :in-theory (union-theories '(m5d-kv-fitted-address booleanp
           (:e s14-kv-store-address-observer-bus) (:e s14-kv-store-address-observer-mask)
           (:e s14-effect-word-expression) (:e m5d-kv-captured-address)
           (:e s14-public-bit-difference) (:e s14-snapshot-verified-proof)
           (:e svar-boolmasks-p) (:e nth) (:e equal))
        (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-each-kv-store-lane-has-its-physical-write-address-contacts
   (implies (and (booleanp v) (bitp bank))
     (let ((lane (s14-kv-store-observer-row v bank)))
       (and (equal (car lane) (if v :vc :kc))
            (equal (nth 1 lane) (* 16384 bank))
            (equal (nth 5 lane) (s14-kv-store-address-observer-bus v))
            (s14-effect-word-contacts-listed (s14-kv-store-address-observer-bus v)))))
   :hints (("Goal"
     :cases ((equal v t) (equal bank 0))
     :in-theory (union-theories '(booleanp bitp (:e equal) (:e car) (:e nth)
           (:e binary-*) (:e s14-kv-store-observer-row) (:e s14-kv-store-address-observer-bus)
           (:e s14-effect-word-contacts-listed))
        (theory 'minimal-theory))
     :do-not-induct t))))

(defthmd s14-kv-store-observer-address-decodes-the-real-known-write-bus
  (let* ((pre (s14-public-native-pre prior 1 rx))
         (row (m5d-kv-fitted-address v prior rx)))
    (implies (and (booleanp v) (bitp bank) (natp row)
                  (s14-native-legal-control-statep prior))
      (equal (s14-lane-address (s14-kv-store-observer-row v bank) t pre)
             (s14-probe-address (if v :vc :kc) (+ row (* 16384 bank))))))
  :hints (("Goal"
    :cases ((equal v t))
    :use (s14-kv-store-observer-bus-agrees-under-its-checked-mask
          s14-each-kv-store-lane-has-its-physical-write-address-contacts
          (:instance m5ds-covered-native-mask-follows-from-the-old-service-state
            (need (s14-kv-store-address-observer-mask v)))
          (:instance s14-effect-compiled-data-and-address-contacts-preserve-every-observer-digit
            (wires (s14-kv-store-address-observer-bus v)) (rst 1)))
    :in-theory (union-theories '(s14-lane-address s14-snapshot-classify-strobes booleanp
          natp bitp (:e bitp) (:e equal) (:e nfix) (:e binary-*) (:e integerp)
          (:e s14-kv-store-address-observer-mask) (:e m5ds-masks-covered) (:e svar-boolmasks-p))
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(fgl::def-fgl-thm s14-fit14-kv-store-row-decodes-to-its-original-coordinate
  (implies (and (booleanp v) (m5d-rkv-index-p ell pos i))
    (and (natp (m5d-kv-row ell pos i))
         (equal (s14-probe-address
                  (if v :vc :kc)
                  (+ (m5d-kv-row ell pos i) (* 16384 (m5d-rkv-bank ell))))
                (list (if v :vc :kc) ell pos i))))
  :rule-classes nil)
