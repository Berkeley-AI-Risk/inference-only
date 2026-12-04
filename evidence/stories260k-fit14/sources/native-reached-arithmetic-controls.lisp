(in-package "SV")
(include-book "native-arithmetic-history" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-arithmetic-registers" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-cursor-observed" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-scratch-store-mux-value" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))

(local (defun s14-reached-arithmetic-cursor-terms ()
  (take 4 (m5d-vg-prior-terms *m5d-vg-cursor-fields*))))

(local (defthmd s14-reached-arithmetic-control-svex-bindings
  (let ((fields (s14-reached-arithmetic-cursor-terms)))
    (and (equal (s14-arithmetic-source-word "busy") (nth 0 fields))
         (equal (s14-arithmetic-source-word "fault") (nth 1 fields))
         (equal (s14-arithmetic-source-word "pc") (nth 2 fields))
         (equal (s14-arithmetic-source-word "age") (nth 3 fields))
         (equal (s14-arithmetic-source-word "rst") (s14-public-limit-term 1 (svex-var "service_rst_n")))
         (equal (s14-arithmetic-source-word "permit") (m5d-vg-contact "chip/service/n216_7"))))
  :hints (("Goal" :in-theory (union-theories '((:e s14-reached-arithmetic-cursor-terms)
      (:e s14-arithmetic-source-word) (:e s14-public-limit-term) (:e svex-var) (:e m5d-vg-contact)
      (:e nth) (:e equal)) (theory 'minimal-theory)) :do-not-induct t))))

(local (defthmd s14-reached-cursor-terms-read-the-first-four-prior-fields
  (let ((read (m5d-vg-cursor-view env)) (terms (s14-reached-arithmetic-cursor-terms)))
    (and (equal (svex-eval (nth 0 terms) env) (nth 0 read))
         (equal (svex-eval (nth 1 terms) env) (nth 1 read))
         (equal (svex-eval (nth 2 terms) env) (nth 2 read))
         (equal (svex-eval (nth 3 terms) env) (nth 3 read))))
  :hints (("Goal" :in-theory (union-theories '(m5d-vg-cursor-view s14-public-read-fields
        (:e s14-reached-arithmetic-cursor-terms) (:e s14-public-previous-term) nth (:e nth)
        (:e zp) (:e endp) (:e binary-+) (:e equal) (:e car) (:e cdr) car-cons cdr-cons)
      (theory 'minimal-theory)) :do-not-induct t))))

(local (defthmd s14-reached-reset-in-selected-environment
  (implies (bitp rst)
    (equal (svex-eval (s14-public-limit-term 1 (svex-var "service_rst_n"))
                      (s14-public-base-env rst rx params prior)) rst))
  :hints (("Goal" :in-theory (enable bitp svex-eval svexlist-eval svex-apply
                   s14-public-limit-term s14-public-base-env svex-env-lookup)))))

(local (defthmd s14-reached-arithmetic-reset-bit-in-the-native-base
  (implies (bitp rst)
    (equal (svex-eval (s14-public-limit-term 1 (svex-var "service_rst_n"))
                      (s14-public-native-base rst rx prior)) rst))
  :hints (("Goal"
    :use ((:instance s14-reached-reset-in-selected-environment (params (cadddr (s14-machine-tables)))))
    :in-theory (union-theories '(s14-public-native-base) (theory 'minimal-theory))
    :do-not-induct t))))

(defthmd s14-reached-arithmetic-controls-read-the-prior-cursor-and-real-pins
  (let ((view (m5d-vg-cursor-view prior)) (env (s14-public-native-base rst rx prior)))
    (implies (bitp rst)
      (and (equal (svex-eval (s14-arithmetic-source-word "busy") env) (nth 0 view))
           (equal (svex-eval (s14-arithmetic-source-word "fault") env) (nth 1 view))
           (equal (svex-eval (s14-arithmetic-source-word "pc") env) (nth 2 view))
           (equal (svex-eval (s14-arithmetic-source-word "age") env) (nth 3 view))
           (equal (svex-eval (s14-arithmetic-source-word "rst") env) rst)
           (equal (svex-eval (s14-arithmetic-source-word "permit") env)
                  (svex-env-lookup "chip/service/n216_7"
                       (mv-nth 1 (s14-native-half-clock prior 0 rst rx nil)))))))
  :hints (("Goal" :use (s14-reached-arithmetic-control-svex-bindings
          m5d-vg-view-reads-the-actual-prior-registers
          s14-reached-arithmetic-reset-bit-in-the-native-base
          (:instance s14-reached-cursor-terms-read-the-first-four-prior-fields
                     (env (s14-public-native-base rst rx prior)))
          (:instance m5d-vg-probe-is-the-real-low-half-clock-contact (name "chip/service/n216_7")))
    :in-theory (union-theories '(svex-rewrite-top-correct (:e s14-machine-tables)
       (:e svex-lookup) (:e car) (:e cdr) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-reached-arithmetic-eval-and
  (implies (and (bitp (svex-eval a env)) (bitp (svex-eval b env)))
    (equal (svex-eval (svex-call 'bitand (list a b)) env)
           (if (and (equal (svex-eval a env) 1) (equal (svex-eval b env) 1)) 1 0)))
  :hints (("Goal" :in-theory (enable svex-eval svexlist-eval svex-apply 4vec-bitand bitp))))

(defun s14-reached-arithmetic-tests-pass-p (tests env)
  (if (endp tests) t
    (and (equal (svex-eval (car tests) env) 1)
         (s14-reached-arithmetic-tests-pass-p (cdr tests) env))))

(defthmd s14-reached-arithmetic-successful-tests-enable-the-guard
  (implies (s14-reached-arithmetic-tests-pass-p tests env)
    (equal (svex-eval (s14-arithmetic-and tests) env) 1))
  :hints (("Goal" :induct (s14-reached-arithmetic-tests-pass-p tests env)
    :in-theory (union-theories '(s14-reached-arithmetic-tests-pass-p s14-arithmetic-and
        s14-reached-arithmetic-eval-and svex-eval-of-quoted (:e svex-kind)
        (:e svex-quote->val) (:e bitp) car-cons cdr-cons) (theory 'minimal-theory)))))

(defthmd s14-reached-arithmetic-eval-integer
  (implies (integerp n) (equal (svex-eval n env) n))
  :hints (("Goal" :in-theory (enable svex-eval svex-kind svex-quote->val 4vec-fix))))

(defthmd s14-reached-cursor-and-real-permit-qualify-the-arithmetic-clock
  (implies (and (natp pc) (natp age) (equal (m5d-vg-cursor-view prior) (list 1 0 pc age i j k ell pos limit))
                (m5d-vg-uncancelled prior rx))
    (equal (svex-eval (s14-arithmetic-live-at pc age) (s14-public-native-base 1 rx prior)) 1))
  :hints (("Goal" :use ((:instance s14-reached-arithmetic-controls-read-the-prior-cursor-and-real-pins (rst 1)))
    :in-theory (union-theories '(s14-arithmetic-live-at m5d-vg-uncancelled
       s14-reached-arithmetic-successful-tests-enable-the-guard s14-reached-arithmetic-tests-pass-p
       s14-arithmetic-eval-case-equal s14-reached-arithmetic-eval-integer natp svex-eval-of-quoted (:e svex-kind) (:e svex-quote->val)
       nth (:e zp) (:e bitp) (:e binary-+) (:e equal) car-cons cdr-cons)
      (theory 'minimal-theory)) :do-not-induct t)))

(defthmd s14-selected-result-pc-is-the-prior-cursor-pc
  (equal (s14-scratch-base-register-word (s14-scratch-selected-pc-field) prior)
         (nth 2 (m5d-vg-cursor-view prior)))
  :hints (("Goal"
    :use ((:instance s14-arithmetic-evaluated-delayed-word-is-the-prior-field
          (field (s14-scratch-selected-pc-field)) (rst 1) (rx 0))
          (:instance s14-reached-cursor-terms-read-the-first-four-prior-fields
                     (env (s14-public-native-base 1 0 prior)))
          (:instance m5d-vg-view-reads-the-actual-prior-registers (rst 1) (rx 0)))
    :in-theory (union-theories '(s14-scratch-base-register-word
       (:e s14-scratch-selected-pc-field) (:e s14-reached-arithmetic-cursor-terms)
       (:e s14-public-previous-term) (:e s14-public-register-key) (:e s14-machine-tables)
       (:e svex-env-boundp) (:e svar-fix) (:e natp)
       (:e nth) (:e equal) (:e car) (:e cdr) car-cons cdr-cons) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

; The history premise names only the actual permit and cursor-support mask.
; The cursor and selected arithmetic state are carried by the induction.
(defun s14-reached-arithmetic-interval-p (prior samples)
  (declare (xargs :measure (acl2-count samples)))
  (if (endp samples) t
    (let ((rx (car samples)))
      (and (s14-reached-arithmetic-interval-p
             (s14-public-native-high prior 1 rx) (cdr samples))
           (bitp rx) (m5d-vg-uncancelled prior rx)
           (m5d-vg-known-words (s14-public-native-base 1 rx prior))))))

(defthmd s14-reached-arithmetic-interval-splits-at-any-prefix
  (iff (s14-reached-arithmetic-interval-p prior (append prefix suffix))
         (and (s14-reached-arithmetic-interval-p prior prefix)
              (s14-reached-arithmetic-interval-p
                (s14-native-arithmetic-history prior prefix) suffix)))
  :hints (("Goal" :induct (s14-reached-arithmetic-interval-p prior prefix)
    :in-theory
    (union-theories '(s14-reached-arithmetic-interval-p s14-native-arithmetic-history
       binary-append endp car-cons cdr-cons) (theory 'minimal-theory)))))

(local (defthmd s14-reached-slot-domain-persists-before-retirement
  (implies (and (s14-progress-domain (list 1 0 pc age i j k ell pos limit))
                (< (1+ age) (acl2::m5d-pc-slot pc ell pos)))
    (s14-progress-domain (list 1 0 pc (1+ age) i j k ell pos limit)))
  :hints (("Goal" :use m5d-running-hardware-has-the-source-coordinate
    :in-theory (union-theories '(s14-progress-domain m5d-clock-signals-p
       nth (:e nth) (:e zp) (:e binary-+) (:e unsigned-byte-p) (:e expt)
       unsigned-byte-p integer-range-p (:e equal) (:e <) (:e not) car-cons cdr-cons)
      (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-reached-arithmetic-one-real-clock-advances-the-live-slot-age
  (let* ((view (list 1 0 pc age i j k ell pos limit))
         (next (list 1 0 pc (1+ age) i j k ell pos limit)))
    (implies (and (equal (m5d-vg-cursor-view prior) view)
                  (s14-progress-domain view)
                  (< (1+ age) (acl2::m5d-pc-slot pc ell pos))
                  (s14-reached-arithmetic-interval-p prior (list rx))
                  (m5d-vg-healthy-contacts prior rx))
      (and (equal (m5d-vg-cursor-view (s14-public-native-high prior 1 rx)) next)
           (s14-progress-domain next))))
  :hints (("Goal"
    :use (m5d-routed-cursor-advances-m1-from-the-actual-prior-registers
          s14-reached-slot-domain-persists-before-retirement)
    :in-theory (union-theories '(s14-reached-arithmetic-interval-p acl2::m5d-pc-target
       acl2::m5d-pc-class (:e equal) (:e endp) car-cons cdr-cons) (theory 'minimal-theory))
    :do-not-induct t)))
