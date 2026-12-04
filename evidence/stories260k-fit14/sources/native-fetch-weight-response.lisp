(in-package "SV")

(include-book "native-fetch-weight-cones" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-fetch-rotary-pins" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))
(local (acl2::set-slow-alist-action nil))

(local
 (defun s14-fetch-weight-contact-layout-p (bank)
   (let ((lane (s14-fetch-weight-lane bank)))
     (and (stringp (nth 2 lane))
          (svex-lookup (nth 2 lane) (cadr (s14-machine-tables)))
          (s14-effect-word-contacts-listed (nth 4 lane))
          (s14-fetch-post-contacts-listed (nth 6 lane))))))

(local
 (defun s14-fetch-weight-check-contacts (n)
   (if (zp n) t
     (and (s14-fetch-weight-contact-layout-p (1- n))
          (s14-fetch-weight-check-contacts (1- n))))))

(local (assert-event (s14-fetch-weight-check-contacts 16)))

(local
 (defthmd s14-fetch-weight-contact-layout-from-prefix
   (implies (and (natp bank) (natp n) (< bank n) (s14-fetch-weight-check-contacts n))
     (s14-fetch-weight-contact-layout-p bank))
   :hints (("Goal" :induct (s14-fetch-weight-check-contacts n)
                    :in-theory (e/d (s14-fetch-weight-check-contacts)
                                    (s14-fetch-weight-contact-layout-p s14-fetch-weight-lane))))))

(local
 (defthmd s14-fetch-weight-contacts-are-in-the-fitted-tables
   (implies (and (natp bank) (< bank 16))
     (let ((lane (s14-fetch-weight-lane bank)))
       (and (stringp (nth 2 lane))
            (svex-lookup (nth 2 lane) (cadr (s14-machine-tables)))
            (s14-effect-word-contacts-listed (nth 4 lane))
            (s14-fetch-post-contacts-listed (nth 6 lane)))))
   :hints (("Goal" :use ((:instance s14-fetch-weight-contact-layout-from-prefix (n 16)))
     :in-theory (union-theories '(s14-fetch-weight-contact-layout-p
                 (:e s14-fetch-weight-check-contacts) (:e natp)) (theory 'minimal-theory))))))

(local
 (defthmd s14-fetch-weight-one-on-a-named-probe-is-the-raw-contact
   (implies (and (svex-env-p snapshot) (stringp wire)
                 (equal (s14-probe-bit wire snapshot) 1))
     (equal (svex-env-lookup wire snapshot) 1))
   :hints (("Goal" :cases ((hons-assoc-equal wire snapshot))
     :in-theory (enable s14-probe-bit hons-get svex-env-lookup svar-fix bitp)))))

(local
 (defthmd s14-fetch-weight-compiled-request-agrees-with-the-observer
   (let ((request (nth 2 (s14-fetch-weight-lane bank)))
         (pre (s14-public-native-pre prior 1 rx)))
     (implies (and (natp bank) (< bank 16) (bitp rx)
                   (equal (s14-probe-bit request pre) 1))
       (equal (svex-eval (s14-fetch-weight-request-term bank) (s14-public-native-base 1 rx prior)) 1)))
   :hints (("Goal"
     :use (s14-fetch-weight-contacts-are-in-the-fitted-tables
           (:instance s14-public-native-preedge-snapshot-is-driven-by-the-fitted-equation
              (wire (nth 2 (s14-fetch-weight-lane bank))) (rst 1))
           (:instance s14-fetch-weight-one-on-a-named-probe-is-the-raw-contact
              (wire (nth 2 (s14-fetch-weight-lane bank))) (snapshot (s14-public-native-pre prior 1 rx)))
           s14-fetch-before-and-after-are-native-contact-environments)
     :in-theory (union-theories '(s14-fetch-weight-request-term) (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-fetch-weight-compiled-address-agrees-with-the-observer
   (let ((index (s14-probe-word (nth 4 (s14-fetch-weight-lane bank))
                                (s14-public-native-pre prior 1 rx))))
     (implies (and (natp bank) (< bank 16) (natp index))
       (equal (svex-eval (s14-fetch-weight-address-term bank) (s14-public-native-base 1 rx prior)) index)))
   :hints (("Goal"
     :use (s14-fetch-weight-contacts-are-in-the-fitted-tables
          (:instance s14-effect-compiled-data-and-address-contacts-preserve-every-observer-digit
              (wires (nth 4 (s14-fetch-weight-lane bank))) (rst 1)))
     :in-theory (union-theories '(s14-fetch-weight-address-term s14-snapshot-classify-strobes (:e natp))
                  (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-fetch-enabled-weight-post-expression-is-the-prom-expression
   (let ((env (s14-public-native-base 1 rx prior)))
     (implies (and (natp bank) (< bank 16)
                   (svex-env-boolmasks-ok env (s14-fetch-weight-observation-masks bank))
                   (equal (svex-eval (s14-fetch-weight-request-term bank) env) 1))
       (equal (svex-eval (s14-fetch-weight-post-term bank) env)
              (svex-eval (s14-fetch-weight-prom-term bank) env))))
   :hints (("Goal"
     :use ((:instance s14-every-enabled-weight-observer-equation-selects-its-authentic-prom
              (env (s14-public-native-base 1 rx prior)))
           (:instance m5d-kv-specialization-respects-the-actual-native-parameter-environment
              (term (s14-effect-when-equal (s14-fetch-weight-request-term bank) 1
                       (s14-public-bit-difference (s14-fetch-weight-post-term bank)
                                                  (s14-fetch-weight-prom-term bank)) 0))))
     :in-theory (union-theories '(s14-fetch-weight-observation-miter
                  s14-public-bit-difference-means-unequal s14-effect-fit-selects-on-real-four-valued-equality
                  svex-eval-of-quoted (:e svex-kind) (:e svex-quote->val) (:e equal))
                  (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-fetch-weight-plane-partsel
   (implies (and (natp index) (integerp image))
     (equal (4vec-part-select index 1 image) (loghead 1 (logtail index image))))
   :hints (("Goal"
     :in-theory (e/d (4vec-part-select 4vec-zero-ext 4vec-rsh 4vec-shift-core
                      2vec-p 2vec->val 2vec 4vec->upper 4vec->lower)
                     (loghead logtail))
     :do-not-induct t))))

(local
 (defthmd s14-fetch-weight-concat-of-integers
   (implies (and (integerp a) (integerp b))
     (equal (4vec-concat 1 a b) (logapp 1 a b)))
   :hints (("Goal" :in-theory (e/d (4vec-concat 4vec->upper 4vec->lower 4vec 2vec 2vec-p) (logapp))))))

(defthm s14-fetch-native-plane-lookup-is-natural
  (natp (s14-prom-plane-lookup w index images))
  :hints (("Goal" :induct (s14-prom-plane-lookup w index images)
                   :in-theory (enable s14-prom-plane-lookup)))
  :rule-classes :type-prescription)

(local
 (defthmd s14-fetch-eval-weight-prom-planes
   (let ((index (svex-eval address env)))
     (implies (and (natp index) (integer-listp images))
       (equal (svex-eval (s14-fetch-weight-prom-planes address images) env)
              (s14-prom-plane-lookup 1 index images))))
   :hints (("Goal" :induct (s14-fetch-weight-prom-planes address images)
     :in-theory (e/d (s14-fetch-weight-prom-planes s14-prom-plane-lookup
                      svex-eval svexlist-eval svex-apply
                      s14-fetch-weight-plane-partsel s14-fetch-weight-concat-of-integers
                      bitops::logapp-of-loghead)
                     (4vec-part-select 4vec-concat logapp loghead logtail
                      bitops::loghead-1-of-logtail))))))

(defthmd s14-fit14-enabled-weight-observer-returns-the-authenticated-ten-bits
  (let* ((lane (s14-fetch-weight-lane bank))
         (pre (s14-public-native-pre prior 1 rx))
         (post (s14-public-native-post prior 1 rx))
         (index (s14-probe-word (nth 4 lane) pre))
         (env (s14-public-native-base 1 rx prior)))
    (implies (and (natp bank) (< bank 16) (bitp rx) (natp index)
                  (equal (s14-probe-bit (nth 2 lane) pre) 1)
                  (svex-env-boolmasks-ok env (s14-fetch-weight-observation-masks bank)))
      (equal (s14-probe-word (nth 6 lane) post)
             (s14-prom-plane-lookup 1 index (nth bank *s14-native-w10*)))))
  :hints (("Goal"
    :use (s14-fetch-weight-contacts-are-in-the-fitted-tables
          s14-fetch-weight-compiled-request-agrees-with-the-observer
          s14-fetch-weight-compiled-address-agrees-with-the-observer
          s14-fetch-enabled-weight-post-expression-is-the-prom-expression
          (:instance s14-fetch-eval-weight-prom-planes
                     (address (s14-fetch-weight-address-term bank))
                     (images (nth bank *s14-native-w10*))
                     (env (s14-public-native-base 1 rx prior)))
          (:instance s14-nth-int-planes (i bank) (banks *s14-native-w10*))
          (:instance s14-fetch-compiled-post-vector-preserves-the-observer-word
                     (wires (nth 6 (s14-fetch-weight-lane bank)))))
    :in-theory (union-theories '(s14-fetch-weight-post-term s14-fetch-weight-prom-term
                 s14-snapshot-classify-strobes (:e s14-int-planes-p) natp
                 (:type-prescription s14-fetch-native-plane-lookup-is-natural))
                (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
