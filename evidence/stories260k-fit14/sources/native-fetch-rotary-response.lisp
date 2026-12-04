(in-package "SV")

(include-book "native-fetch-rotary-pins" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))
(local (acl2::set-slow-alist-action nil))

(assert-event
 (and (s14-effect-word-contacts-listed (nth 4 (s14-fetch-rotary-lane)))
      (s14-fetch-post-contacts-listed (nth 6 (s14-fetch-rotary-lane)))
      (stringp (nth 2 (s14-fetch-rotary-lane)))
      (svex-lookup (nth 2 (s14-fetch-rotary-lane)) (cadr (s14-machine-tables)))))

(local
 (defthmd s14-fetch-one-on-a-string-probe-is-the-raw-contact
   (implies (and (svex-env-p snapshot) (stringp wire)
                 (equal (s14-probe-bit wire snapshot) 1))
     (equal (svex-env-lookup wire snapshot) 1))
   :hints (("Goal" :cases ((hons-assoc-equal wire snapshot))
     :in-theory (enable s14-probe-bit hons-get svex-env-lookup svar-fix bitp)))))

(local
 (defthmd s14-fetch-rotary-compiled-request-agrees-with-the-observer
   (implies (and (bitp rx)
                 (equal (s14-probe-bit (nth 2 (s14-fetch-rotary-lane))
                                        (s14-public-native-pre prior 1 rx)) 1))
     (equal (svex-eval (s14-fetch-rotary-request-term) (s14-public-native-base 1 rx prior)) 1))
   :hints (("Goal"
     :use ((:instance s14-public-native-preedge-snapshot-is-driven-by-the-fitted-equation
              (wire (nth 2 (s14-fetch-rotary-lane))) (rst 1))
           (:instance s14-fetch-one-on-a-string-probe-is-the-raw-contact
              (wire (nth 2 (s14-fetch-rotary-lane))) (snapshot (s14-public-native-pre prior 1 rx)))
           s14-fetch-before-and-after-are-native-contact-environments)
     :in-theory (union-theories '(s14-fetch-rotary-request-term
                  (:e s14-fetch-rotary-lane) (:e nth) (:e svex-lookup) (:e s14-machine-tables)
                  (:e car) (:e cdr) (:e bitp) (:e stringp) (:e equal))
                  (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-fetch-rotary-compiled-address-agrees-with-the-observer
   (implies (natp (s14-probe-word (nth 4 (s14-fetch-rotary-lane))
                                   (s14-public-native-pre prior 1 rx)))
     (equal (svex-eval (s14-fetch-rotary-address-term) (s14-public-native-base 1 rx prior))
            (s14-probe-word (nth 4 (s14-fetch-rotary-lane)) (s14-public-native-pre prior 1 rx))))
   :hints (("Goal"
     :use ((:instance s14-effect-compiled-data-and-address-contacts-preserve-every-observer-digit
              (wires (nth 4 (s14-fetch-rotary-lane))) (rst 1)))
     :in-theory (union-theories '(s14-fetch-rotary-address-term s14-snapshot-classify-strobes
                  (:e s14-fetch-rotary-lane) (:e nth) (:e natp) (:e s14-effect-word-contacts-listed))
                  (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-fetch-enabled-rotary-post-expression-is-the-prom-expression
   (let ((env (s14-public-native-base 1 rx prior)))
     (implies (and (svex-env-boolmasks-ok env (s14-fetch-rotary-observation-masks))
                   (equal (svex-eval (s14-fetch-rotary-request-term) env) 1))
       (equal (svex-eval (s14-fetch-rotary-post-term) env)
              (svex-eval (s14-fetch-rotary-prom-term) env))))
   :hints (("Goal"
     :use ((:instance s14-enabled-rotary-observer-equations-select-the-authentic-prom
              (env (s14-public-native-base 1 rx prior)))
           (:instance m5d-kv-specialization-respects-the-actual-native-parameter-environment
              (term (s14-effect-when-equal (s14-fetch-rotary-request-term) 1
                       (s14-public-bit-difference (s14-fetch-rotary-post-term)
                                                  (s14-fetch-rotary-prom-term)) 0))))
     :in-theory (union-theories '(s14-fetch-rotary-observation-miter
                  s14-public-bit-difference-means-unequal s14-effect-fit-selects-on-real-four-valued-equality
                  svex-eval-of-quoted (:e svex-kind) (:e svex-quote->val) (:e equal))
                  (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-fetch-rotary-shift-and-select-exactly-sixteen-bits
   (implies (and (natp index) (integerp image))
     (equal (4vec-part-select (4vec-concat 4 0 index) 16 image)
            (loghead 16 (logtail (* 16 index) image))))
   :hints (("Goal"
     :in-theory (e/d (4vec-part-select 4vec-concat 4vec-zero-ext 4vec-rsh 4vec-shift-core
                      2vec-p 2vec->val 2vec 4vec->upper 4vec->lower
                      logapp bitops::ash-is-expt-*-x acl2::expt2)
                     (loghead logtail))
     :do-not-induct t))))

(local
 (defthmd s14-fetch-eval-rotary-prom-form
   (implies (and (integerp image) (natp (svex-eval address env)))
     (equal (svex-eval (svex-call 'partsel
                        (list (svex-call 'concat (list 4 0 address)) 16 (svex-quote image))) env)
            (loghead 16 (logtail (* 16 (svex-eval address env)) image))))
   :hints (("Goal"
     :use ((:instance s14-fetch-rotary-shift-and-select-exactly-sixteen-bits
              (index (svex-eval address env))))
     :in-theory (e/d (svex-eval svexlist-eval svex-apply svex-kind svex-quote->val)
                     (4vec-part-select 4vec-concat loghead logtail))
     :do-not-induct t))))

(local
 (defthmd s14-fetch-eval-rotary-prom-term
   (implies (natp (svex-eval (s14-fetch-rotary-address-term) env))
     (equal (svex-eval (s14-fetch-rotary-prom-term) env)
            (loghead 16 (logtail (* 16 (svex-eval (s14-fetch-rotary-address-term) env))
                                (car *s14-native-rotary*)))))
   :hints (("Goal"
     :use ((:instance s14-fetch-eval-rotary-prom-form
              (address (s14-fetch-rotary-address-term)) (image (car *s14-native-rotary*))))
     :in-theory (union-theories '(s14-fetch-rotary-prom-term (:e integerp) (:e car))
                    (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-fit14-enabled-rotary-observer-returns-the-authenticated-sixteen-bits
  (let* ((lane (s14-fetch-rotary-lane))
         (pre (s14-public-native-pre prior 1 rx))
         (post (s14-public-native-post prior 1 rx))
         (index (s14-probe-word (nth 4 lane) pre))
         (env (s14-public-native-base 1 rx prior)))
    (implies (and (bitp rx) (natp index) (equal (s14-probe-bit (nth 2 lane) pre) 1)
                  (svex-env-boolmasks-ok env (s14-fetch-rotary-observation-masks)))
      (equal (s14-probe-word (nth 6 lane) post)
             (loghead 16 (logtail (* 16 index) (car *s14-native-rotary*))))))
  :hints (("Goal"
    :use (s14-fetch-rotary-compiled-request-agrees-with-the-observer
          s14-fetch-rotary-compiled-address-agrees-with-the-observer
          s14-fetch-enabled-rotary-post-expression-is-the-prom-expression
          (:instance s14-fetch-eval-rotary-prom-term (env (s14-public-native-base 1 rx prior)))
          (:instance s14-fetch-compiled-post-vector-preserves-the-observer-word
            (wires (nth 6 (s14-fetch-rotary-lane)))))
    :in-theory (union-theories '(s14-fetch-rotary-post-term s14-snapshot-classify-strobes
                 (:e s14-fetch-rotary-lane) (:e nth) (:e s14-fetch-post-contacts-listed)
                 (:type-prescription acl2::loghead-type) natp)
                (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
