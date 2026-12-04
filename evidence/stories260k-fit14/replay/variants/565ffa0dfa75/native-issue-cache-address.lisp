; Check the K and V write-address wires at ISSUE, before either write enable.
(in-package "SV")

(include-book "native-issue-address-domain" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-kv-store-observer" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-effect-issue-sample" :dir :fit14-v2 :uncertified-okp nil
              :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))

(defund s14-cache-issue-address-guard (v)
  (let ((old (m5d-vg-prior-terms *m5d-vg-cursor-fields*)))
    (m5d-vg-all (list (m5d-vg-test '=== (nth 2 old) (if v 39 38))
                       (m5d-vg-test '=== (nth 3 old) 2)
                       (m5d-vg-test '< (nth 4 old) 32)))))

(defund s14-cache-issue-address-selected (v)
  (svex-rewrite-top
    (svex-call '? (list (s14-cache-issue-address-guard v)
                        (m5d-kv-captured-address v) (m5d-kv-address-target)))))

(defund s14-cache-issue-address-mask (v)
  (m5d-vg-masks
    (svexlist-variable-mask-alist
      (list (s14-public-bit-difference (s14-cache-issue-address-selected v)
                                      (m5d-kv-address-target))))))

(local
 (defthmd s14-cache-issue-selects-the-address-when-its-guard-is-one
   (implies (equal (svex-eval (s14-cache-issue-address-guard v) env) 1)
     (equal (svex-eval (s14-cache-issue-address-selected v) env)
            (svex-eval (m5d-kv-captured-address v) env)))
   :hints (("Goal"
     :in-theory (e/d (s14-cache-issue-address-selected svex-rewrite-top-correct
                     svex-eval svexlist-eval svex-apply 4vec-? 3vec-?)
                    (s14-cache-issue-address-guard m5d-kv-captured-address m5d-kv-address-target))
     :do-not '(preprocess) :do-not-induct t))))

(defun s14-check-one-age-two-cache-address (v name)
  (declare (xargs :mode :program))
  (let* ((mask (s14-cache-issue-address-mask v))
         (miter (s14-public-bit-difference (s14-cache-issue-address-selected v)
                                          (m5d-kv-address-target)))
         (proof (s14-public-proof-for-difference miter mask)))
    `(defthmd ,name
       (implies (and (equal (svex-eval (s14-cache-issue-address-guard ,v) env) 1)
                     (svex-env-boolmasks-ok env (s14-cache-issue-address-mask ,v)))
         (equal (svex-eval (m5d-kv-captured-address ,v) env)
                (svex-eval (m5d-kv-address-target) env)))
       :hints (("Goal"
         :use ((:instance s14-cache-issue-selects-the-address-when-its-guard-is-one (v ,v))
               (:instance s14-public-verified-outputs-agree
                 (lhs (s14-cache-issue-address-selected ,v)) (rhs (m5d-kv-address-target))
                 (masks (s14-cache-issue-address-mask ,v)) (proof ',proof)))
         :in-theory (union-theories '((:e s14-cache-issue-address-selected)
               (:e s14-cache-issue-address-mask) (:e m5d-kv-address-target)
               (:e s14-public-bit-difference) (:e s14-snapshot-verified-proof)
               (:e svar-boolmasks-p))
            (theory 'minimal-theory))
         :do-not '(preprocess) :do-not-induct t)))))

(make-event (value (s14-check-one-age-two-cache-address nil
                     's14-fitted-k-address-cone-at-issue-age-two)))
(make-event (value (s14-check-one-age-two-cache-address t
                     's14-fitted-v-address-cone-at-issue-age-two)))

(local (defthmd s14-cache-issue-eval-concat
 (implies (member-equal w '(2 5 7))
  (equal (svex-eval (svex-call 'concat (list w a b)) env)
         (4vec-concat w (svex-eval a env) (svex-eval b env))))
 :hints (("Goal" :in-theory (enable svex-eval svexlist-eval svex-apply)))))
(local (defthmd s14-cache-issue-concat-integer
 (implies (and (natp w) (integerp a) (integerp b))
          (equal (4vec-concat w a b) (logapp w a b)))
 :hints (("Goal" :in-theory (enable 4vec-concat 4vec->upper 4vec->lower 2vec-p 2vec->val)))))

(local
 (defthmd s14-cache-issue-target-concatenates-the-old-row-digits
   (let ((view (m5d-vg-cursor-view env)))
     (implies (and (integerp (nth 4 view)) (integerp (nth 7 view)) (integerp (nth 8 view)))
       (equal (svex-eval (m5d-kv-address-target) env)
              (m5d-kv-row (nth 7 view) (nth 8 view) (nth 4 view)))))
   :hints (("Goal"
     :use ((:instance s14-event-routed-old-field-of-environment (i 4))
           (:instance s14-event-routed-old-field-of-environment (i 7))
           (:instance s14-event-routed-old-field-of-environment (i 8)))
     :in-theory (union-theories '(m5d-kv-address-target m5d-kv-row s14-public-limit-term
          s14-cache-issue-eval-concat s14-cache-issue-concat-integer (:e m5d-vg-prior-terms) (:e nth)
          (:e member-equal) (:e natp) (:e <) (:e zp) (:e binary-+) (:e integerp)
          (:t logapp) (:t loghead) bitops::logapp-of-j-0
          svex-eval-of-quoted (:e svex-kind) (:e svex-quote->val))
         (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-cache-address-issue-cursor-enables-the-checked-age-two-cone
   (let* ((pc (if v 39 38)) (view (m5d-vg-cursor-view prior))
          (env (s14-public-native-base 1 rx prior)))
     (implies (and (booleanp v) (equal (nth 2 view) pc) (equal (nth 3 view) 2)
                   (natp (nth 4 view)) (< (nth 4 view) 32))
       (equal (svex-eval (s14-cache-issue-address-guard v) env) 1)))
   :hints (("Goal"
     :cases ((equal v t))
     :use ((:instance m5d-vg-view-reads-the-actual-prior-registers (rst 1))
           (:instance s14-event-routed-old-field-of-environment (i 2)
                      (env (s14-public-native-base 1 rx prior)))
           (:instance s14-event-routed-old-field-of-environment (i 3)
                      (env (s14-public-native-base 1 rx prior)))
           (:instance s14-event-routed-old-field-of-environment (i 4)
                      (env (s14-public-native-base 1 rx prior))))
     :in-theory (union-theories '(s14-cache-issue-address-guard m5d-vg-all
             s14-event-routed-conjoin-selected-bit s14-event-routed-vg-less
             s14-event-routed-vg-equal s14-event-routed-eval-int svex-eval-of-quoted
             natp booleanp (:e <) (:e equal) (:e member-equal)
             (:e svex-kind) (:e svex-quote->val) (:e m5d-vg-all)
             (:e m5d-vg-prior-terms) (:e nth) (:e zp) (:e integerp) car-cons cdr-cons)
        (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-two-cache-address-cones-have-known-bits
   (implies (and (booleanp v) (s14-native-legal-control-statep prior))
     (svex-env-boolmasks-ok (s14-public-native-base 1 rx prior)
                           (s14-cache-issue-address-mask v)))
   :hints (("Goal"
     :cases ((equal v t))
     :use ((:instance m5ds-covered-native-mask-follows-from-the-old-service-state
            (need (s14-cache-issue-address-mask v))))
     :in-theory (union-theories '((:e s14-cache-issue-address-mask)
          (:e m5ds-masks-covered) (:e svar-boolmasks-p) (:e booleanp) booleanp)
        (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-age-two-cache-issue-address-is-the-packed-row-of-the-real-write-port
  (let* ((view (m5d-vg-cursor-view prior)) (pc (nth 2 view))
         (ell (nth 7 view)) (pos (nth 8 view)) (i (nth 4 view))
         (v (equal pc 39)))
    (implies (and (s14-progress-domain view) (equal (nth 3 view) 2)
                  (or (equal pc 38) (equal pc 39))
                  (s14-native-legal-control-statep prior)
                  (equal (svex-env-lookup "chip/service/n216_7"
                            (s14-public-native-pre prior 1 rx)) 1))
      (equal (m5d-kv-fitted-address v prior rx) (m5d-kv-row ell pos i))))
  :hints (("Goal"
    :cases ((equal (nth 2 (m5d-vg-cursor-view prior)) 38))
    :use ((:instance s14-active-issue-cursor-digits-fit-the-packed-destination-domain
            (view (m5d-vg-cursor-view prior)))
          (:instance s14-cache-address-issue-cursor-enables-the-checked-age-two-cone
            (v (equal (nth 2 (m5d-vg-cursor-view prior)) 39)))
          (:instance s14-two-cache-address-cones-have-known-bits
            (v (equal (nth 2 (m5d-vg-cursor-view prior)) 39)))
          (:instance s14-fitted-k-address-cone-at-issue-age-two (env (s14-public-native-base 1 rx prior)))
          (:instance s14-fitted-v-address-cone-at-issue-age-two (env (s14-public-native-base 1 rx prior)))
          (:instance s14-cache-issue-target-concatenates-the-old-row-digits (env (s14-public-native-base 1 rx prior)))
          (:instance m5d-vg-view-reads-the-actual-prior-registers (rst 1)))
    :in-theory (union-theories '(m5d-kv-fitted-address
          unsigned-byte-p integer-range-p natp nth (:e nth) (:e expt) (:e <)
          (:e booleanp) (:e member-equal) (:e zp) (:e equal) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess fertilize generalize eliminate-destructors) :do-not-induct t)))
