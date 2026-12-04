(in-package "SV")

(include-book "native-intake-transaction-prefix" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-scratch-observer-payload" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-joint-scalar-observer-word" :dir :fit14-fetch-data :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "std/lists/take" :dir :system))
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))
(local (acl2::set-slow-alist-action nil))

(local
 (defthmd s14-ordinary-fetch-variable-evaluation
   (equal (svex-eval (svex-var key) env) (svex-env-lookup key env))
   :hints (("Goal" :in-theory (enable svex-eval)))))

(defun s14-ordinary-fetch-lane (bank)
  (if (assoc-eq bank *s14-physical-scalar-registers*)
      (s14-scalar-native-lane bank)
    (s14-native-scratch-row bank)))

; The word widths come from the same catalog as the packed ISSUE fields.
(defthm s14-ordinary-fetch-catalog-matches-the-physical-response-banks
  (and (iff (s14-intake-ordinarily-signed-role-p bank) (s14-intake-response-bank-p bank))
       (implies (s14-intake-response-bank-p bank)
         (let ((lane (s14-ordinary-fetch-lane bank))
               (width (s14-ordinary-source-width bank)))
           (and (symbolp bank) bank (equal (car lane) bank)
                (posp width) (equal (len (nth 6 lane)) width)
                (true-listp (nth 6 lane)) (string-listp (nth 6 lane)) (stringp (nth 2 lane))
                (equal (nth 8 lane) 1)
                (equal (nth (s14-scratch-lane-position bank acl2::*s14-native-event-lanes*)
                            acl2::*s14-native-event-lanes*) lane)
                (iff (assoc-eq bank *s14-physical-scalar-registers*)
                     (not (assoc-eq bank acl2::*s14-scratch-layout*)))
                (if (assoc-eq bank *s14-physical-scalar-registers*)
                    (equal (s14-scalar-m1-width bank) width)
                  (equal (cadddr (assoc-eq bank acl2::*s14-scratch-layout*)) width))))))
  :rule-classes nil
  :hints (("Goal" :in-theory (union-theories
    '(s14-intake-ordinarily-signed-role-p s14-intake-response-bank-p s14-ordinary-fetch-lane
      s14-ordinary-source-width s14-scratch-lane-position assoc-equal member-equal
      (:e s14-scalar-native-lane) (:e s14-native-scratch-row) (:e s14-scalar-m1-width)
      nth (:e nth) (:e len) (:e true-listp) (:e string-listp) (:e natp) (:e posp) (:e stringp)
      (:e symbolp) (:e car) (:e cdr) (:e equal) (:e consp) (:e endp) (:e zp)
      (:e binary-+) car-cons cdr-cons)
    (theory 'minimal-theory)) :do-not-induct t)))

(local
 (defun s14-ordinary-scalar-old-pin-equation-p (bank bit)
   (let* ((wire (nth bit (nth 6 (s14-scalar-native-lane bank))))
          (key (s14-public-register-key (s14-scalar-fitted-operand-path bank))))
     (and (stringp wire) (svex-lookup wire (cadr (s14-machine-tables)))
          (equal (m5d-kv-pre-pin wire)
                 (svex-rewrite-top (s14-fetch-pin-slice bit (svex-var key))))))))

(local
 (defun s14-ordinary-scalar-old-pins-p (bank n)
   (or (zp n)
       (and (s14-ordinary-scalar-old-pin-equation-p bank (1- n))
            (s14-ordinary-scalar-old-pins-p bank (1- n))))))

(local
 (defun s14-ordinary-scalar-old-pin-catalog-p (rows)
   (if (endp rows) t
     (let ((bank (caar rows)))
       (and (s14-ordinary-scalar-old-pins-p bank (s14-scalar-m1-width bank))
            (s14-ordinary-scalar-old-pin-catalog-p (cdr rows)))))))

(local (assert-event (s14-ordinary-scalar-old-pin-catalog-p *s14-physical-scalar-registers*)))

(local
 (defthmd s14-ordinary-scalar-old-pin-catalog-covers-a-bank
   (implies (and (assoc-eq bank rows) (s14-ordinary-scalar-old-pin-catalog-p rows))
            (s14-ordinary-scalar-old-pins-p bank (s14-scalar-m1-width bank)))
   :hints (("Goal" :induct (len rows)
             :in-theory (e/d (s14-ordinary-scalar-old-pin-catalog-p assoc-equal)
                             (s14-ordinary-scalar-old-pins-p s14-scalar-m1-width))))))

(local
 (defthmd s14-ordinary-scalar-old-pins-cover-one-bit
   (implies (and (natp bit) (natp n) (< bit n) (s14-ordinary-scalar-old-pins-p bank n))
            (s14-ordinary-scalar-old-pin-equation-p bank bit))
   :hints (("Goal" :induct (s14-ordinary-scalar-old-pins-p bank n)
             :in-theory (e/d (s14-ordinary-scalar-old-pins-p)
                             (s14-ordinary-scalar-old-pin-equation-p))))))

(local
 (defthmd s14-ordinary-scalar-fitted-width-is-natural
   (implies (assoc-eq bank *s14-physical-scalar-registers*)
            (natp (s14-scalar-m1-width bank)))
   :hints (("Goal"
     :in-theory (union-theories '(assoc-equal (:e s14-scalar-m1-width)
                   (:e natp) (:e equal) (:e car) (:e cdr) (:e endp) car-cons cdr-cons)
                 (theory 'minimal-theory))
     :do-not-induct t))))

(local
 (defthmd s14-ordinary-scalar-operand-pin-sees-the-old-register
   (b* ((name (s14-scalar-fitted-operand-path bank))
        (wire (nth bit (nth 6 (s14-scalar-native-lane bank))))
        (pre (s14-public-native-pre prior 1 rx))
        (raw (svex-env-lookup (s14-public-register-key name) prior)))
     (implies (and (assoc-eq bank *s14-physical-scalar-registers*)
                   (natp bit) (< bit (s14-scalar-m1-width bank)))
       (and (stringp wire)
            (equal (svex-env-lookup wire pre) (4vec-concat 1 (4vec-rsh bit raw) 0)))))
   :hints (("Goal"
     :use (s14-ordinary-scalar-fitted-width-is-natural
           (:instance s14-ordinary-scalar-old-pin-catalog-covers-a-bank
                     (rows *s14-physical-scalar-registers*))
           (:instance s14-ordinary-scalar-old-pins-cover-one-bit (n (s14-scalar-m1-width bank)))
           (:instance m5d-vg-probe-is-the-real-low-half-clock-contact
                     (rst 1) (name (nth bit (nth 6 (s14-scalar-native-lane bank)))))
           (:instance m5d-kv-specialization-respects-the-actual-native-parameter-environment
                     (term (m5d-vg-contact (nth bit (nth 6 (s14-scalar-native-lane bank))))))
           (:instance s14-fetch-pin-slice-evaluates
                     (term (svex-var (s14-public-register-key (s14-scalar-fitted-operand-path bank))))
                     (env (s14-public-native-base 1 rx prior)))
           (:instance m5d-kv-raw-previous-state-is-the-actual-delayed-register
                     (name (s14-scalar-fitted-operand-path bank))))
     :in-theory (union-theories '(s14-ordinary-scalar-old-pin-equation-p
           (:e s14-ordinary-scalar-old-pin-catalog-p) s14-intake-response-bank-p
           m5d-kv-pre-pin svex-rewrite-top-correct s14-ordinary-fetch-variable-evaluation
           s14-public-native-pre s14-native-observed-rise mv-nth (:e mv-nth)
           (:e equal) (:e zp) (:e binary-+) car-cons cdr-cons)
       (theory 'minimal-theory))
     :do-not-induct t))))

(local
 (defun s14-ordinary-fetch-prefix-word (bank n machine)
   (if (assoc-eq bank *s14-physical-scalar-registers*)
       (s14-scalar-native-part (s14-scalar-fitted-operand-path bank) n machine)
     (s14-scratch-visible-word bank (caddr (assoc-eq bank acl2::*s14-scratch-layout*))
                               n nil 0 machine))))

(local
 (defun s14-ordinary-fetch-wires (bank n)
   (if (zp n) nil
     (append (s14-ordinary-fetch-wires bank (1- n))
             (list (nth (1- n) (nth 6 (s14-ordinary-fetch-lane bank))))))))

(local
 (defthmd s14-ordinary-fetch-wires-are-the-prefix-of-the-lane
   (implies (natp n)
     (equal (s14-ordinary-fetch-wires bank n)
            (take n (nth 6 (s14-ordinary-fetch-lane bank)))))
   :hints (("Goal" :induct (s14-ordinary-fetch-wires bank n)
             :in-theory (e/d (s14-ordinary-fetch-wires acl2::take-as-append-and-nth)
                             (s14-ordinary-fetch-lane take nth))))) )

(local
 (defthmd s14-ordinary-fetch-lane-wire-is-a-string
   (implies (and (string-listp wires) (natp n) (< n (len wires)))
            (stringp (nth n wires)))
   :hints (("Goal" :induct (nth n wires) :in-theory (enable string-listp nth)))))

(local
 (defthmd s14-ordinary-fetch-lane-wire-reads-the-delayed-digit
   (let* ((wire (nth bit (nth 6 (s14-ordinary-fetch-lane bank))))
          (snapshot (s14-public-native-pre prior 1 rx))
          (value (svex-env-lookup wire snapshot))
          (scalarp (assoc-eq bank *s14-physical-scalar-registers*)))
     (implies (and (s14-intake-response-bank-p bank) (natp bit)
                   (< bit (s14-ordinary-source-width bank)))
       (and (stringp wire)
            (equal value
              (if scalarp
                  (4vec-concat 1
                    (4vec-rsh bit (svex-env-lookup
                      (s14-public-register-key (s14-scalar-fitted-operand-path bank)) prior)) 0)
                (s14-scratch-registered-output-bit bank
                  (caddr (assoc-eq bank acl2::*s14-scratch-layout*)) bit prior))))))
   :hints (("Goal"
     :use (s14-ordinary-fetch-catalog-matches-the-physical-response-banks
           s14-ordinary-scalar-operand-pin-sees-the-old-register
           s14-every-labelled-fitted-scratch-output-is-the-actual-register
           (:instance s14-ordinary-fetch-lane-wire-is-a-string (n bit)
             (wires (nth 6 (s14-ordinary-fetch-lane bank)))))
     :in-theory (union-theories '(s14-ordinary-fetch-lane s14-scratch-visible-bitp
              s14-public-native-pre s14-native-observed-rise
              mv-nth (:e mv-nth) car-cons cdr-cons (:e equal))
       (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-ordinary-fetch-scratch-prefix-step
   (implies (natp bit)
     (equal (s14-scratch-visible-word bank packed (1+ bit) nil 0 prior)
            (4vec-concat bit (s14-scratch-visible-word bank packed bit nil 0 prior)
                         (s14-scratch-registered-output-bit bank packed bit prior))))
   :hints (("Goal"
     :expand ((s14-scratch-visible-word bank packed (1+ bit) nil 0 prior))
     :in-theory (union-theories '(acl2::fold-consts-in-+ acl2::zp-open acl2::unicity-of-0 acl2::fix natp
                                    (:e binary-+) (:e equal))
                 (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-ordinary-fetch-prefix-step-follows-the-next-delayed-digit
   (let* ((wire (nth bit (nth 6 (s14-ordinary-fetch-lane bank))))
          (pre (s14-public-native-pre prior 1 rx))
          (raw (svex-env-lookup wire pre)))
     (implies (and (s14-intake-response-bank-p bank) (natp bit)
                   (< bit (s14-ordinary-source-width bank)))
       (and (s14-fetch-one-bit-pins (list wire) pre)
            (equal (4vec-concat bit (s14-ordinary-fetch-prefix-word bank bit prior)
                               (4vec-concat 1 raw 0))
                   (s14-ordinary-fetch-prefix-word bank (1+ bit) prior)))))
   :hints (("Goal"
     :use (s14-ordinary-fetch-lane-wire-reads-the-delayed-digit
          (:instance s14-fetch-cut-at-the-next-bit (n bit)
            (x (svex-env-lookup (s14-public-register-key (s14-scalar-fitted-operand-path bank)) prior))))
     :expand ((s14-fetch-one-bit-pins (list (nth bit (nth 6 (s14-ordinary-fetch-lane bank))))
                                    (s14-public-native-pre prior 1 rx))
              (s14-fetch-one-bit-pins nil (s14-public-native-pre prior 1 rx)))
     :in-theory (union-theories '(s14-ordinary-fetch-prefix-word s14-scalar-native-part
          s14-scratch-registered-output-bit s14-fetch-slice-of-slice-is-one-bit
          s14-ordinary-fetch-scratch-prefix-step
          acl2::fold-consts-in-+ acl2::zp-open natp (:e zp) (:e binary-+) (:e equal) car-cons cdr-cons)
        (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-ordinary-fetch-wire-prefix-has-its-declared-length
   (implies (natp n)
            (equal (len (s14-ordinary-fetch-wires bank n)) n))
   :hints (("Goal" :induct (s14-ordinary-fetch-wires bank n)
             :in-theory (e/d (s14-ordinary-fetch-wires)
                             (s14-ordinary-fetch-lane nth))))))

(local
 (defthmd s14-ordinary-fetch-prefix-samples-the-real-response
   (b* ((snapshot (s14-public-native-pre prior 1 rx))
        (wires (s14-ordinary-fetch-wires bank n)))
     (implies (and (s14-intake-response-bank-p bank)
                   (natp n) (<= n (s14-ordinary-source-width bank)))
       (and (s14-fetch-one-bit-pins wires snapshot)
            (equal (s14-fetch-pin-vector wires snapshot)
                   (s14-ordinary-fetch-prefix-word bank n prior)))))
   :hints (("Goal" :induct (s14-ordinary-fetch-wires bank n)
     :in-theory (union-theories '(s14-ordinary-fetch-wires
          s14-ordinary-fetch-wire-prefix-has-its-declared-length
          s14-fetch-one-bit-pin-widths-compose s14-fetch-vector-appends-the-next-physical-bit
          acl2::fold-consts-in-+ acl2::unicity-of-0 acl2::fix natp zp (:e binary-+) (:e equal) (:e <)
          (:e s14-scratch-visible-word) (:e 4vec-rsh) (:e s14-fetch-pin-vector)
          (:e s14-fetch-one-bit-pins) acl2::zp-open
          (:meta acl2::cancel_plus-lessp-correct) (:meta acl2::cancel_plus-equal-correct))
        (theory 'minimal-theory))
     :do-not '(preprocess))
    ("Subgoal *1/1"
     :expand ((s14-fetch-one-bit-pins nil (s14-public-native-pre prior 1 rx))
              (s14-fetch-pin-vector nil (s14-public-native-pre prior 1 rx))
              (s14-scratch-visible-word bank (caddr (assoc-eq bank acl2::*s14-scratch-layout*)) n nil 0 prior))
     :in-theory (enable s14-ordinary-fetch-prefix-word s14-scalar-native-part 4vec-concat-of-0))
    ("Subgoal *1/2"
     :use ((:instance s14-ordinary-fetch-prefix-step-follows-the-next-delayed-digit (bit (1- n))))))))

(local
 (defthmd s14-ordinary-fetch-full-prefix-is-the-actual-response
   (implies (s14-intake-response-bank-p bank)
     (equal (s14-ordinary-fetch-prefix-word bank (s14-ordinary-source-width bank) prior)
            (s14-intake-read-response bank prior)))
   :hints (("Goal"
     :use s14-ordinary-fetch-catalog-matches-the-physical-response-banks
     :in-theory (union-theories '(s14-ordinary-fetch-prefix-word s14-intake-read-response
             s14-ordinary-fetch-lane s14-scalar-fitted-operand-path s14-scalar-actual-word
             (:e equal) (:e not) (:e car) (:e cdr))
          (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-ordinary-fetch-known-register-is-the-actual-issue-observer-word
  (b* ((lane (s14-ordinary-fetch-lane bank))
       (width (s14-ordinary-source-width bank))
       (pre (s14-public-native-pre prior 1 rx))
       (raw (s14-intake-read-response bank prior)))
    (implies (and (s14-intake-response-bank-p bank) (natp raw))
      (equal (s14-lane-word lane nil pre)
             (logext width raw))))
  :hints (("Goal"
    :use (s14-ordinary-fetch-catalog-matches-the-physical-response-banks
          s14-fetch-before-and-after-are-native-contact-environments
          s14-ordinary-fetch-full-prefix-is-the-actual-response
          (:instance s14-ordinary-fetch-wires-are-the-prefix-of-the-lane
            (n (s14-ordinary-source-width bank)))
          (:instance s14-ordinary-fetch-prefix-samples-the-real-response
            (n (s14-ordinary-source-width bank)))
          (:instance s14-fetch-probe-reports-the-known-physical-vector
            (wires (nth 6 (s14-ordinary-fetch-lane bank)))
            (snapshot (s14-public-native-pre prior 1 rx))))
    :in-theory (union-theories '(s14-lane-word posp natp acl2::take-of-len-free
          acl2::list-fix-when-true-listp (:e equal) (:e not))
        (theory 'minimal-theory))
    :do-not-induct t)))

(defthmd s14-ordinary-fetch-known-successor-is-the-actual-fetch-observer-word
  (b* ((lane (s14-ordinary-fetch-lane bank))
       (width (s14-ordinary-source-width bank))
       (post (s14-public-native-post prior 1 rx))
       (raw (s14-intake-read-response bank (s14-public-native-high prior 1 rx))))
    (implies (and (s14-intake-response-bank-p bank) (bitp rx) (natp raw))
      (equal (s14-lane-word lane nil post)
             (logext width raw))))
  :hints (("Goal"
    :use (s14-ordinary-fetch-catalog-matches-the-physical-response-banks
          s14-known-fitted-scratch-read-word-is-exactly-the-physical-observer-payload
          s14-known-fitted-scalar-operand-is-the-exact-signed-observer-read-word)
    :in-theory (union-theories '(s14-intake-read-response s14-ordinary-fetch-lane
          s14-intake-response-bank-p s14-scratch-fetched-word (:e equal))
        (theory 'minimal-theory))
    :do-not-induct t)))
