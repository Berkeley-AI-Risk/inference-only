; The first 23 lanes are ordinary. Check the fitted contacts of this
; projection with the same released-clock guard as the full FETCH table,
; omitting just the special ROM or exponential dispatch index.
(in-package "SV")

(include-book "native-joint-fetch-cursor" :dir :fit14-fetch-data :uncertified-okp nil
              :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-joint-scheduled-port-mask" :dir :fit14-fetch-data :uncertified-okp nil
              :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "std/lists/take" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (value-triple (acl2::tshell-ensure)))
(local (acl2::set-slow-alist-action nil))

(defund s14-ordinary-fetch-clock-lanes ()
  (take (len *s14-effect-banks*) acl2::*s14-native-event-lanes*))

(assert-event
 (and (equal (len *s14-effect-banks*) 23)
      (equal (strip-cars (s14-ordinary-fetch-clock-lanes)) *s14-effect-banks*)
      (s14-snapshot-catalog-listed (s14-ordinary-fetch-clock-lanes)
                                  (s14-snapshot-extra-table) (cadr (s14-machine-tables)))))

(defund s14-ordinary-fetch-clock-table-mask (pc age layer)
  (loghead (* 2 (len *s14-effect-banks*))
           (s14-fetch-table-mask (list pc age 0) layer)))

(local
 (defund s14-ordinary-fetch-clock-guard (pc age)
   (let* ((old (m5d-vg-prior-terms *m5d-vg-cursor-fields*))
          (i (nth 4 old)) (j (nth 5 old)) (ell (nth 7 old)) (pos (nth 8 old))
          (layer (m5d-vg-test '< ell 5))
          (lane (if (member-equal pc '(38 39)) (m5d-vg-test '< i 32)
                  (if (member-equal pc '(43 51))
                      (m5d-vg-all
                        (list (m5d-vg-test '< i 8)
                              (m5d-vg-test '=== (m5d-vg-test '< pos j) 0)))
                    1))))
     (m5d-vg-all
       (list (m5d-vg-test '=== (s14-public-limit-term 1 (svex-var "service_rst_n")) 1)
             (m5d-vg-test '=== (s14-public-pre-contact "chip/service/n216_7") 1)
             (m5d-vg-test '=== (nth 0 old) 1)
             (m5d-vg-test '=== (nth 1 old) 0)
             (m5d-vg-test '=== (nth 2 old) (nfix pc))
             (m5d-vg-test '=== (nth 3 old) (nfix age))
             layer lane)))))

(local
 (defund s14-ordinary-fetch-clock-expected (pc age)
   (let ((ell (s14-public-previous-term (nth 7 *m5d-vg-cursor-fields*))))
     (s14-effect-when-equal ell 4 (s14-ordinary-fetch-clock-table-mask pc age 4)
                                (s14-ordinary-fetch-clock-table-mask pc age 0)))))

(local
 (defund s14-ordinary-fetch-clock-pair (pc age)
   (let ((guard (s14-ordinary-fetch-clock-guard pc age)))
     (list (s14-effect-when-equal guard 1
              (s14-snapshot-catalog-expression (s14-ordinary-fetch-clock-lanes)) 0)
           (s14-effect-when-equal guard 1 (s14-ordinary-fetch-clock-expected pc age) 0)))))

(defun s14-ordinary-fetch-clock-cases (n)
   (if (zp n) nil
     (cons (list (1- n) 0)
       (cons (list (1- n) 1) (s14-ordinary-fetch-clock-cases (1- n))))))

(local
 (defun s14-ordinary-fetch-clock-certs (cases)
   (declare (xargs :mode :program))
   (if (endp cases) nil
     (b* ((site (car cases))
          (pair (s14-ordinary-fetch-clock-pair (car site) (cadr site)))
          (- (cw "Ordinary FETCH clock ~x0~%" site))
          (proof (s14-public-proof-for-difference (s14-public-bit-difference (car pair) (cadr pair))
                                                  *s14-native-cursor-non-exp-mask*)))
       (acons site proof (s14-ordinary-fetch-clock-certs (cdr cases)))))))

(local
 (make-event
   (value `(defconst *s14-ordinary-fetch-clock-proofs*
             ',(s14-ordinary-fetch-clock-certs (s14-ordinary-fetch-clock-cases 104))))))

(local
 (defun s14-ordinary-fetch-clock-proofs-p (proofs)
   (if (endp proofs) t
     (let* ((site (caar proofs))
            (pair (s14-ordinary-fetch-clock-pair (car site) (cadr site))))
       (and (s14-snapshot-verified-proof (s14-public-bit-difference (car pair) (cadr pair))
               *s14-native-cursor-non-exp-mask* (cdar proofs))
            (s14-ordinary-fetch-clock-proofs-p (cdr proofs)))))))

(local
 (defund s14-ordinary-fetch-clock-proof-table ()
   *s14-ordinary-fetch-clock-proofs*))

(local
 (defthm s14-ordinary-fetch-clock-proof-table-is-checked
   (and (equal (strip-cars (s14-ordinary-fetch-clock-proof-table))
               (s14-ordinary-fetch-clock-cases 104))
        (s14-ordinary-fetch-clock-proofs-p (s14-ordinary-fetch-clock-proof-table)))
   :rule-classes nil
   :hints (("Goal"
     :in-theory (union-theories '((:e s14-ordinary-fetch-clock-proof-table)
                  (:e s14-ordinary-fetch-clock-cases) (:e s14-ordinary-fetch-clock-proofs-p) (:e strip-cars))
        (theory 'minimal-theory))))))

(local
 (defthmd s14-ordinary-fetch-clock-verified-site-proof
   (let ((pair (s14-ordinary-fetch-clock-pair (car site) (cadr site))))
     (implies (and (member-equal site (strip-cars proofs))
                   (s14-ordinary-fetch-clock-proofs-p proofs))
       (s14-snapshot-verified-proof (s14-public-bit-difference (car pair) (cadr pair))
         *s14-native-cursor-non-exp-mask* (cdr (assoc-equal site proofs)))))
   :hints (("Goal" :induct (len proofs)
      :in-theory (union-theories '((:induction len) s14-ordinary-fetch-clock-proofs-p member-equal
                    strip-cars assoc-equal endp car-cons cdr-cons)
                   (theory 'minimal-theory))))))

(defthmd s14-ordinary-fetch-clock-case-covers-pc-and-age
   (implies (and (natp pc) (natp n) (< pc n) (or (equal age 0) (equal age 1)))
            (member-equal (list pc age) (s14-ordinary-fetch-clock-cases n)))
   :hints (("Goal" :induct (s14-ordinary-fetch-clock-cases n)
            :in-theory (enable s14-ordinary-fetch-clock-cases))
           ("Subgoal *1/2" :cases ((equal pc (1- n))))))

(local
 (defthmd s14-ordinary-fetch-clock-guarded-contacts-match-the-table
   (let ((pair (s14-ordinary-fetch-clock-pair pc age)))
     (implies (and (natp pc) (< pc 104) (or (equal age 0) (equal age 1))
                   (svex-env-boolmasks-ok env *s14-native-cursor-non-exp-mask*))
       (equal (svex-eval (car pair) env) (svex-eval (cadr pair) env))))
   :hints (("Goal"
     :use (s14-ordinary-fetch-clock-proof-table-is-checked
           (:instance s14-ordinary-fetch-clock-case-covers-pc-and-age (n 104))
           (:instance s14-ordinary-fetch-clock-verified-site-proof
             (site (list pc age)) (proofs (s14-ordinary-fetch-clock-proof-table)))
           (:instance s14-public-verified-outputs-agree
             (lhs (car (s14-ordinary-fetch-clock-pair pc age)))
             (rhs (cadr (s14-ordinary-fetch-clock-pair pc age)))
             (masks *s14-native-cursor-non-exp-mask*)
             (proof (cdr (assoc-equal (list pc age) (s14-ordinary-fetch-clock-proof-table))))))
     :in-theory (union-theories '((:e svar-boolmasks-p) (:e natp) car-cons cdr-cons)
       (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-ordinary-fetch-clock-active-guard
   (implies (and (equal (svex-eval (s14-public-limit-term 1 (svex-var "service_rst_n")) env) 1)
                 (equal (svex-eval (s14-public-pre-contact "chip/service/n216_7") env) 1)
                 (s14-fetch-source-cursor-p pc age (m5d-vg-cursor-view env)))
     (equal (svex-eval (s14-ordinary-fetch-clock-guard pc age) env) 1))
   :hints (("Goal"
     :in-theory (union-theories '(s14-ordinary-fetch-clock-guard s14-fetch-source-cursor-p
          s14-event-routed-conjoin-selected-bit m5d-vg-all s14-event-routed-vg-equal s14-event-routed-vg-less
          s14-event-routed-old-field-of-environment s14-event-routed-eval-int (:type-prescription nfix) natp
          (:e natp) (:e endp) endp (:e integerp) (:e <) car-cons cdr-cons)
         (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-ordinary-fetch-clock-fitted-mask-is-natural
   (natp (s14-ordinary-fetch-clock-table-mask pc age layer))
   :hints (("Goal" :in-theory (enable s14-ordinary-fetch-clock-table-mask))))

(local
 (defthmd s14-ordinary-fetch-clock-expected-evaluates-at-the-reached-layer
   (equal (svex-eval (s14-ordinary-fetch-clock-expected pc age) env)
          (s14-ordinary-fetch-clock-table-mask pc age (s14-fetch-site-layer (m5d-vg-cursor-view env))))
   :hints (("Goal"
     :use ((:instance s14-event-routed-old-field-of-environment (i 7))
           (:instance s14-ordinary-fetch-clock-fitted-mask-is-natural (layer 0))
           (:instance s14-ordinary-fetch-clock-fitted-mask-is-natural (layer 4)))
     :in-theory (union-theories '(s14-ordinary-fetch-clock-expected s14-fetch-site-layer
          s14-effect-fit-selects-on-real-four-valued-equality (:e s14-public-previous-term)
          (:e m5d-vg-prior-terms) (:e nth) (:e natp) (:e <) s14-event-routed-eval-int natp (:e integerp))
         (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-ordinary-fetch-clock-observer-uses-the-compiled-contacts
   (equal (s14-sampled-storage-strobes (s14-ordinary-fetch-clock-lanes)
             (s14-public-native-pre prior 1 rx))
          (s14-snapshot-classify-strobes
            (svex-eval (s14-snapshot-catalog-expression (s14-ordinary-fetch-clock-lanes))
                         (s14-public-native-base 1 rx prior))))
   :hints (("Goal"
     :use ((:instance s14-snapshot-original-observer-classifies-all-native-lanes
              (lanes (s14-ordinary-fetch-clock-lanes)) (pre (s14-public-native-pre prior 1 rx)))
           (:instance s14-snapshot-literal-catalog-yields-whole-native-sample
              (lanes (s14-ordinary-fetch-clock-lanes)) (rst 1))
           (:instance s14-event-routed-one-pre (rst 1))
           (:instance s14-event-routed-one-base (rst 1)))
     :in-theory (union-theories '((:e s14-snapshot-catalog-listed) (:e s14-ordinary-fetch-clock-lanes)
                        (:e s14-snapshot-extra-table) (:e s14-machine-tables))
       (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defthm s14-ordinary-fetch-clock-measures-the-actual-46-port-strobes
  (b* ((view (m5d-vg-cursor-view prior))
       (pc (nth 2 view)) (age (nth 3 view))
       (rx (cadr pins))
       (pre (s14-public-native-pre prior 1 rx)))
    (implies (and (s14-joint-public-and-storage-alignment rom prior phase ref)
                  (equal (acl2::m5ds-phase pins ref) :run)
                  (bitp rx) (s14-native-non-exp-cursor-status-state-known prior)
                  (or (equal age 0) (equal age 1)))
      (equal (s14-sampled-storage-strobes (s14-ordinary-fetch-clock-lanes) pre)
             (s14-ordinary-fetch-clock-table-mask pc age (s14-fetch-site-layer view)))))
  :rule-classes nil
  :hints (("Goal"
    :use (s14-joint-running-cursor-supplies-the-legal-fitted-fetch-coordinates
          s14-aligned-original-running-clock-has-released-physical-permit
          (:instance s14-ordinary-fetch-clock-guarded-contacts-match-the-table
            (pc (nth 2 (m5d-vg-cursor-view prior))) (age (nth 3 (m5d-vg-cursor-view prior)))
            (env (s14-public-native-base 1 (cadr pins) prior)))
          (:instance s14-non-exp-cursor-mask-follows-from-fitted-prior-state (rst 1) (rx (cadr pins)))
          (:instance m5d-vg-view-reads-the-actual-prior-registers (rst 1) (rx (cadr pins)))
          (:instance s14-uart-base-and-command-cut-share-the-sampled-reset (rst 1) (rx (cadr pins)))
          (:instance s14-public-native-preedge-snapshot-is-driven-by-the-fitted-equation
            (wire "chip/service/n216_7") (rst 1) (rx (cadr pins)))
          (:instance s14-ordinary-fetch-clock-observer-uses-the-compiled-contacts (rx (cadr pins))))
    :in-theory (union-theories '(s14-ordinary-fetch-clock-pair s14-ordinary-fetch-clock-active-guard
          s14-ordinary-fetch-clock-expected-evaluates-at-the-reached-layer
          s14-ordinary-fetch-clock-fitted-mask-is-natural s14-snapshot-classify-strobes
          s14-effect-fit-selects-on-real-four-valued-equality s14-joint-public-and-storage-alignment
          s14-event-routed-reset-limit-is-the-public-bit s14-native-non-exp-cursor-mask-known
          (:e s14-machine-tables) (:e svex-lookup) (:e car) (:e cdr) (:e assoc-equal) (:e bitp)
          car-cons cdr-cons svex-eval-of-quoted (:e svex-kind) (:e svex-quote->val))
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
