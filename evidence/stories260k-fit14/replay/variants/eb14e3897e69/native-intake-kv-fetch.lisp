; Identify the exact cache row in the real age-zero observer output.
(in-package "SV")

(include-book "native-intake-kv-issue" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "routed-kv-read-observer" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))

(local
 (defthmd s14-intake-kv-observer-cut-is-the-native-pre-edge
   (equal (m5d-kv-board-low prior rx) (s14-public-native-pre prior 1 rx))
   :hints (("Goal"
            :in-theory (union-theories '(m5d-kv-board-low s14-public-native-pre
                                         s14-native-observed-rise s14-half-clock-has-pair-shape
                                         mv-nth (:e mv-nth) (:e zp) (:e binary-+) car-cons cdr-cons)
                                      (theory 'minimal-theory))
            :do-not-induct t))))

(local
 (defthmd s14-intake-kv-native-pre-cut-is-an-environment
   (svex-env-p (s14-public-native-pre prior 1 rx))
   :hints (("Goal" :use ((:instance s14-native-half-returns-environments (level 0) (rst 1) (postp nil)))
            :in-theory (union-theories '(s14-public-native-pre s14-native-observed-rise
                                         s14-half-clock-has-pair-shape mv-nth (:e mv-nth)
                                         (:e zp) (:e binary-+) car-cons cdr-cons)
                                      (theory 'minimal-theory))
            :do-not-induct t))))

(local
 (defthmd s14-intake-kv-observer-strobe-is-the-checked-physical-bit
   (b* ((pre (s14-public-native-pre prior 1 rx))
        (wire (m5d-kv-read-pin v bank))
        (value (m5d-kv-probe-bit wire prior rx)))
     (implies (and (booleanp v) (bitp bank) (bitp value))
       (equal (s14-probe-bit (nth 2 (s14-kv-observer-row v bank)) pre) value)))
   :hints (("Goal" :cases ((equal v t) (equal bank 0))
            :use (m5d-kv-actual-read-enable-is-the-original-bank-pin
                  s14-intake-kv-observer-cut-is-the-native-pre-edge
                  s14-intake-kv-native-pre-cut-is-an-environment
                  (:instance s14-reset-contact-is-real-probe-when-known
                             (wire (m5d-kv-read-pin v bank))
                             (snapshot (s14-public-native-pre prior 1 rx))))
            :in-theory (union-theories '(s14-reset-contact booleanp bitp (:e bitp) (:e equal)
                                         (:e stringp) (:e m5d-kv-read-pin)
                                         (:e s14-kv-observer-row) (:e nth))
                                      (theory 'minimal-theory))
            :do-not-induct t))))

(local
 (defun s14-intake-kv-choose-active-row (role lanes idx pre post)
   (if (endp lanes)
       nil
     (let ((lane (car lanes)))
       (if (and (eq role (car lane)) (eql (s14-probe-bit (nth 2 lane) pre) 1))
           (list role idx (s14-lane-address lane nil pre) (s14-lane-word lane nil post))
         (s14-intake-kv-choose-active-row role (cdr lanes) (1+ (nfix idx)) pre post))))))

(local
 (defthmd s14-intake-kv-choose-active-row-is-the-native-search
   (implies (member-eq role '(:kc :vc))
     (equal (assoc-eq role (s14-active-physical-rows lanes idx nil pre post))
            (s14-intake-kv-choose-active-row role lanes idx pre post)))
   :hints (("Goal" :induct (s14-intake-kv-choose-active-row role lanes idx pre post)
            :in-theory (e/d (s14-intake-kv-choose-active-row s14-active-physical-rows assoc-equal)
                            (s14-probe-bit s14-lane-address s14-lane-word))))))

(local
 (defthm s14-intake-kv-removing-a-row-of-another-role-preserves-search
   (implies (not (equal role (car row)))
     (equal (assoc-equal role (remove1-equal row rows))
            (assoc-equal role rows)))
   :hints (("Goal" :induct (remove1-equal row rows)
            :in-theory (enable assoc-equal remove1-equal)))))

(local
 (defthmd s14-intake-kv-ordering-preserves-the-first-row-for-each-role
   (equal (assoc-equal role (s14-order-physical-reads roles rows))
          (assoc-equal role rows))
   :hints (("Goal" :induct (s14-order-physical-reads roles rows)
            :in-theory (enable s14-order-physical-reads)))))

(local
 (defthmd s14-intake-kv-only-two-catalog-lanes-are-eligible-for-each-role
   (let* ((role (s14-intake-kv-role v))
          (lane (s14-kv-observer-row v bank)))
     (implies (and (booleanp v) (bitp bank)
                   (equal (s14-probe-bit (nth 2 lane) pre) 1)
                   (implies (equal bank 1)
                     (equal (s14-probe-bit (nth 2 (s14-kv-observer-row v 0)) pre) 0)))
       (equal (s14-intake-kv-choose-active-row role acl2::*s14-native-event-lanes* 0 pre post)
              (list role (s14-intake-kv-lane-index v bank)
                    (s14-lane-address lane nil pre) (s14-lane-word lane nil post)))))
   :hints (("Goal" :cases ((equal v t) (equal bank 0))
            :in-theory (union-theories '(s14-intake-kv-choose-active-row s14-intake-kv-role
                                         booleanp bitp (:e equal) (:e endp) (:e nth) (:e car) (:e cdr)
                                         (:e binary-+) (:e s14-kv-observer-row)
                                         (:e s14-intake-kv-lane-index) (:e nfix))
                                      (theory 'minimal-theory))
            :do-not-induct t))))

(local
 (defthmd s14-intake-kv-ordered-row-is-the-selected-catalog-lane
   (b* ((role (s14-intake-kv-role v))
        (lane (s14-kv-observer-row v bank))
        (pre (s14-public-native-pre prior 1 rx))
        (post (s14-public-native-post prior 1 rx)))
     (implies (and (booleanp v) (bitp bank)
                   (equal (s14-probe-bit (nth 2 lane) pre) 1)
                   (implies (equal bank 1)
                     (equal (s14-probe-bit (nth 2 (s14-kv-observer-row v 0)) pre) 0)))
       (equal (assoc-eq role (s14-intake-ordered-rows (s14-intake-kv-pc v) prior rx))
              (list role (s14-intake-kv-lane-index v bank)
                    (s14-lane-address lane nil pre) (s14-lane-word lane nil post)))))
   :hints (("Goal" :cases ((equal v t))
            :use ((:instance s14-intake-kv-only-two-catalog-lanes-are-eligible-for-each-role
                             (pre (s14-public-native-pre prior 1 rx))
                             (post (s14-public-native-post prior 1 rx))))
            :in-theory (union-theories '(s14-intake-ordered-rows s14-intake-capture-rows
                                         s14-intake-kv-ordering-preserves-the-first-row-for-each-role
                                         s14-intake-kv-choose-active-row-is-the-native-search
                                         s14-intake-kv-role booleanp member-equal (:e equal)
                                         (:e member-equal) s14-public-native-pre s14-public-native-post)
                                      (theory 'minimal-theory))
            :do-not-induct t))))

(defthmd s14-intake-kv-the-real-age-zero-read-supplies-the-exact-original-cache-row
  (implies (and (s14-intake-kv-prefix-p v prior rx0 rx1 rx2 history start rom)
                (s14-native-legal-control-statep prior)
                (s14-kv-depth-bits-known prior))
    (s14-intake-kv-age-zero-row-p v prior rx0 history start rom))
  :hints (("Goal"
           :use (s14-intake-kv-original-word-captures-at-age-zero-and-holds-at-age-one
                 s14-intake-kv-prefix-supplies-both-fitted-read-clocks
                 (:instance s14-checked-cursor-masks-supply-the-shared-kv-running-premise (rx rx0))
                 (:instance s14-intake-kv-clock-p-supplies-both-fitted-read-clocks
                            (i (nth 4 (m5d-vg-cursor-view prior))) (j (nth 5 (m5d-vg-cursor-view prior)))
                            (k (nth 6 (m5d-vg-cursor-view prior))) (ell (nth 7 (m5d-vg-cursor-view prior)))
                            (pos (nth 8 (m5d-vg-cursor-view prior))) (limit (nth 9 (m5d-vg-cursor-view prior))))
                 (:instance s14-fit14-observer-reports-the-original-kv-address-and-signed-operand
                            (rx rx0)
                            (i (nth 4 (m5d-vg-cursor-view prior))) (j (nth 5 (m5d-vg-cursor-view prior)))
                            (k (nth 6 (m5d-vg-cursor-view prior))) (ell (nth 7 (m5d-vg-cursor-view prior)))
                            (pos (nth 8 (m5d-vg-cursor-view prior))) (limit (nth 9 (m5d-vg-cursor-view prior)))
                            (ram (acl2::tp-get :ram (s14-intake-kv-reference history start rom)))
                            (tape (acl2::tp-get :tape (s14-intake-kv-reference history start rom))))
                 (:instance s14-public-state-and-kv-depth-bits-type-the-actual-fitted-read (bank 0) (rx rx0))
                 (:instance m5d-real-kv-read-enabled-only-for-its-attention-instruction-and-depth
                            (pc (s14-intake-kv-pc v)) (age 0) (bank 0) (rx rx0)
                            (i (nth 4 (m5d-vg-cursor-view prior))) (j (nth 5 (m5d-vg-cursor-view prior)))
                            (k (nth 6 (m5d-vg-cursor-view prior))) (ell (nth 7 (m5d-vg-cursor-view prior)))
                            (pos (nth 8 (m5d-vg-cursor-view prior))) (limit (nth 9 (m5d-vg-cursor-view prior))))
                 (:instance s14-intake-kv-observer-strobe-is-the-checked-physical-bit (bank 0) (rx rx0))
                 (:instance s14-intake-kv-ordered-row-is-the-selected-catalog-lane
                            (bank (m5d-rkv-bank (nth 7 (m5d-vg-cursor-view prior)))) (rx rx0))
                 (:instance s14-intake-kv-observer-cut-is-the-native-pre-edge (rx rx0)))
           :in-theory (union-theories '(s14-intake-kv-prefix-p s14-intake-kv-source-aligned-p
                                        s14-intake-kv-clock-p s14-intake-prefix-p
                                        s14-intake-kv-age-zero-row-p s14-intake-kv-original-argument
                                        s14-intake-kv-pc m5d-rkv-read-active m5d-rkv-bank m5d-rkv-healthy-clock
                                        (:e equal) (:e bitp) (:e nth) (:e binary-+) (:e zp))
                                     (theory 'minimal-theory))
           :do-not-induct t)))

(defthmd s14-intake-kv-real-fetch-and-hold-supply-the-full-cache-argument
  (b* ((pc (s14-intake-kv-pc v))
       (role (s14-intake-kv-role v))
       (middle (s14-public-native-high prior 1 rx0)))
    (implies (and (s14-intake-kv-prefix-p v prior rx0 rx1 rx2 history start rom)
                  (s14-native-legal-control-statep prior)
                  (s14-kv-depth-bits-known prior))
      (s14-intake-argument-p role (s14-intake-kv-original-argument history start rom)
                             (s14-intake-ordered-rows pc prior rx0)
                             (s14-intake-ordered-rows pc middle rx1)
                             prior rx0 rx1 rx2)))
  :hints (("Goal"
           :use (s14-intake-kv-the-real-age-zero-read-supplies-the-exact-original-cache-row
                 s14-intake-kv-exact-observer-row-and-response-satisfy-the-intake-argument)
           :in-theory (theory 'minimal-theory))))

(defthmd s14-intake-kv-v2-issue-reconstructs-the-original-cache-argument
  (b* ((pc (s14-intake-kv-pc v))
       (issue (s14-intake-age-two-state prior rx0 rx1))
       (pre (s14-public-native-pre issue 1 rx2))
       (history-rows (s14-intake-history-addresses pc prior rx0 rx1))
       (argument (s14-intake-kv-original-argument history start rom)))
    (implies (and (s14-intake-kv-prefix-p v prior rx0 rx1 rx2 history start rom)
                  (s14-native-legal-control-statep prior)
                  (s14-kv-depth-bits-known prior))
      (equal (nth 2 (s14-observed-issue-args (cadr (nth pc *s14-native-observer-roles*))
                                             history-rows (s14-control-sample :i pre) pre))
             (list (car argument) (cadr argument)))))
  :hints (("Goal"
           :use (s14-intake-kv-the-real-age-zero-read-supplies-the-exact-original-cache-row
                 (:instance s14-intake-kv-v2-issue-reconstructs-the-original-cache-argument-from-the-fitted-row
                            (owner nil)))
           :in-theory (union-theories '(car-cons cdr-cons) (theory 'minimal-theory)))))
