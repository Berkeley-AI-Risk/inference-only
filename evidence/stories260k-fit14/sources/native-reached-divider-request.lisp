; Join the literal reference transaction to the actual fitted divider input.
(in-package "SV")

(include-book "native-reached-variable-divisor-cursor" :uncertified-okp nil
              :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "cursor-arguments" :uncertified-okp nil
              :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "routed-tape-fetch-model" :uncertified-okp nil
              :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "native-intake-iterative-contacts" :uncertified-okp nil
              :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-iterative-operand-binding" :uncertified-okp nil
              :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-iterative-readiness" :uncertified-okp nil
              :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system
                     :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system
                     :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil))
(local (acl2::set-slow-alist-action nil))
(local (in-theory (disable acl2::stories260k-fixed-rom (:e acl2::stories260k-fixed-rom)
                           acl2::tp-cycle acl2::m5ds-next s14-public-native-high)))

(defconst *s14-variable-divider-request-sites* '(8 52 65 82 96))
(defconst *s14-immediate-divider-request-sites* '(12 16 20 26 27 34 35 45 55 69 73 86))

(assert-event
 (let ((partition (append *s14-variable-divider-request-sites*
                          *s14-immediate-divider-request-sites*)))
   (and (equal *s14-div-sites* '(8 12 16 20 26 27 34 35 45 52 55 65 69 73 82 86 96))
        (equal (len partition) 17)
        (subsetp-equal *s14-div-sites* partition)
        (subsetp-equal partition *s14-div-sites*))))

(defun s14-divider-transaction-denominator (tx)
  (cadadr (cadr tx)))

(defund s14-divider-template-denominator (pc locals ram rom tape)
  (cadadr (acl2::tp-args (cddr (nth pc *s14-pc-insns*)) locals ram rom tape)))

; These are the literal second operands in the certified 17-site program.
(local
 (defthmd s14-divider-catalog-denominator-operand
   (implies (member-equal pc *s14-div-sites*)
     (let ((arg (cadddr (nth pc *s14-pc-insns*))))
       (cond ((equal pc 52) (equal arg '(:sum (acl2::head acl2::i))))
             ((equal pc 82) (equal arg '(:a)))
             ((member-equal pc *s14-variable-divider-request-sites*)
              (equal arg '(:den)))
             (t (member-equal arg '(256 512 16384 8388608))))))
   :hints (("Goal"
     :in-theory (union-theories '(member-equal nth (:e nth) (:e equal)
          (:e car) (:e cdr) (:e zp) (:e binary-+) car-cons cdr-cons)
        (theory 'minimal-theory))
     :do-not-induct t))))

(local
 (defthmd s14-second-divider-operand-is-its-original-fetch
   (implies (consp (cdr args))
     (equal (cadadr (acl2::tp-args args locals ram rom tape))
            (if (consp (cadr args))
                (acl2::tp-read (acl2::tp-address (cadr args) locals) ram rom tape)
              (acl2::tp-index (cadr args) locals))))
   :hints (("Goal"
     :expand ((acl2::tp-args args locals ram rom tape)
              (acl2::tp-args (cdr args) locals ram rom tape))
     :in-theory (union-theories '(car-cons cdr-cons)
       (theory 'minimal-theory))))))

(local
 (defthmd s14-divider-catalog-has-two-source-operands
   (implies (member-equal pc *s14-div-sites*)
     (consp (cdddr (nth pc *s14-pc-insns*))))
   :hints (("Goal"
     :in-theory (union-theories '(member-equal nth (:e nth) (:e equal)
          (:e car) (:e cdr) (:e zp) (:e binary-+) car-cons cdr-cons)
        (theory 'minimal-theory))
     :do-not-induct t))))

(local
 (defthmd s14-divider-template-denominator-is-invariant-under-matched-counters
   (implies (and (member-equal pc *s14-div-sites*)
                 (equal (nfix (acl2::tp-get 'acl2::i a)) (nfix (acl2::tp-get 'acl2::i b))))
     (equal (s14-divider-template-denominator pc a ram rom tape)
            (s14-divider-template-denominator pc b ram rom tape)))
   :hints (("Goal"
     :use (s14-divider-catalog-denominator-operand s14-divider-catalog-has-two-source-operands
           (:instance s14-second-divider-operand-is-its-original-fetch
             (args (cddr (nth pc *s14-pc-insns*))) (locals a))
           (:instance s14-second-divider-operand-is-its-original-fetch
             (args (cddr (nth pc *s14-pc-insns*))) (locals b)))
     :in-theory (e/d (s14-divider-template-denominator
                      acl2::tp-address acl2::tp-indices acl2::tp-index)
                    (acl2::tp-read acl2::tp-get acl2::tp-args floor nfix nth))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defund s14-divider-source-uses-fitted-instruction-p (pc ell pos)
   (equal (nth (acl2::m5d-within-block pc) (cadr (acl2::m5d-source-block pc ell pos)))
          (nth pc *s14-pc-insns*))))

(local
 (defun s14-divider-source-sites-match-p (pcs ell pos)
   (if (endp pcs) t
     (and (s14-divider-source-uses-fitted-instruction-p (car pcs) ell pos)
          (s14-divider-source-sites-match-p (cdr pcs) ell pos)))))

(local
 (defun s14-divider-source-layers-match-p (n pos)
   (if (zp n) t
     (and (s14-divider-source-sites-match-p *s14-div-sites* (1- n) pos)
          (s14-divider-source-layers-match-p (1- n) pos)))))

(local
 (defun s14-divider-source-positions-match-p (n)
   (if (zp n) t
     (and (s14-divider-source-layers-match-p 5 (1- n))
          (s14-divider-source-positions-match-p (1- n))))))

(local
 (defthmd s14-divider-source-matching-sites-cover-each-pc
   (implies (and (member-equal pc pcs) (s14-divider-source-sites-match-p pcs ell pos))
     (s14-divider-source-uses-fitted-instruction-p pc ell pos))
   :hints (("Goal" :induct (len pcs)
     :in-theory (enable s14-divider-source-sites-match-p)))))

(local
 (defthmd s14-divider-source-matching-layers-cover-each-layer
   (implies (and (natp ell) (natp n) (< ell n) (s14-divider-source-layers-match-p n pos))
     (s14-divider-source-sites-match-p *s14-div-sites* ell pos))
   :hints (("Goal" :induct (s14-divider-source-layers-match-p n pos)))))

(local
 (defthmd s14-divider-source-matching-positions-cover-each-position
   (implies (and (natp pos) (natp n) (< pos n) (s14-divider-source-positions-match-p n))
     (s14-divider-source-layers-match-p 5 pos))
   :hints (("Goal" :induct (s14-divider-source-positions-match-p n)))))

(local
 (defthmd s14-literal-divider-decode-uses-its-fitted-row-and-counter
   (let* ((block (acl2::m5d-source-block pc ell pos))
          (decoded (acl2::tp-decode block (acl2::m5d-pc-index pc ell pos i j k))))
     (implies (and (member-equal pc *s14-div-sites*)
                   (acl2::m5d-live-coordinate-p pc age i j k ell pos limit))
       (and (equal (car decoded) (nth pc *s14-pc-insns*))
            (equal (nfix (acl2::tp-get 'acl2::i (cadr decoded)))
                   (nfix (acl2::tp-get 'acl2::i (s14-entry-locals i j k ell pos)))))))
   :hints (("Goal"
     :use ((:instance s14-divider-source-matching-positions-cover-each-position (n 128))
           (:instance s14-divider-source-matching-layers-cover-each-layer (n 5))
           (:instance s14-divider-source-matching-sites-cover-each-pc (pcs *s14-div-sites*))
           (:instance acl2::m5d-literal-m1-decode-uses-the-physical-indices-layer-and-position
             (acl2::pc pc) (acl2::age age) (acl2::i i) (acl2::j j) (acl2::k k)
             (acl2::ell ell) (acl2::pos pos) (acl2::limit limit)))
     :in-theory (union-theories '(s14-divider-source-uses-fitted-instruction-p
          (:e s14-divider-source-positions-match-p) acl2::m5d-live-coordinate-p
          acl2::m5d-hardware-coordinate-p acl2::m5d-pc-dim acl2::m5d-loop-bindings
          s14-entry-locals pairlis$ acl2::tp-get assoc-equal nfix natp (:e len)
          (:e equal) (:e <) (:e natp) (:e car) (:e cdr) car-cons cdr-cons)
       (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-divider-catalog-instructions-are-divides
   (implies (member-equal pc *s14-div-sites*)
     (equal (car (nth pc *s14-pc-insns*)) :div))
   :hints (("Goal"
     :in-theory (union-theories '(member-equal nth (:e nth) (:e equal)
          (:e car) (:e cdr) (:e zp) (:e binary-+) car-cons cdr-cons)
       (theory 'minimal-theory))))))

(defthmd s14-original-divider-transaction-selects-the-fitted-template-denominator
  (let* ((tx (acl2::m5d-cursor-transaction pc i j k ell pos ram rom tape))
         (locals (s14-entry-locals i j k ell pos)))
    (implies (and (member-equal pc *s14-div-sites*)
                  (acl2::m5d-live-coordinate-p pc age i j k ell pos limit))
      (equal (s14-divider-transaction-denominator tx)
             (s14-divider-template-denominator pc locals ram rom tape))))
  :hints (("Goal"
    :use (s14-divider-catalog-instructions-are-divides
          s14-literal-divider-decode-uses-its-fitted-row-and-counter
          (:instance s14-divider-template-denominator-is-invariant-under-matched-counters
            (a (s14-entry-locals i j k ell pos))
            (b (cadr (acl2::tp-decode (acl2::m5d-source-block pc ell pos)
                       (acl2::m5d-pc-index pc ell pos i j k))))))
    :in-theory (union-theories '(acl2::m5d-cursor-transaction acl2::tp-transaction
         s14-divider-template-denominator s14-divider-transaction-denominator
         s14-entry-locals nth (:e nth)
         (:e zp) (:e binary-+) (:e equal) car-cons cdr-cons)
      (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-immediate-divider-template-denominator-is-positive-and-fits
  (let ((d (s14-divider-template-denominator pc locals ram rom tape)))
    (implies (member-equal pc *s14-immediate-divider-request-sites*)
      (and (member-equal d '(256 512 16384 8388608))
           (posp d) (unsigned-byte-p 64 d))))
  :hints (("Goal"
    :use (s14-divider-catalog-denominator-operand s14-divider-catalog-has-two-source-operands
          (:instance s14-second-divider-operand-is-its-original-fetch
            (args (cddr (nth pc *s14-pc-insns*)))))
    :in-theory (e/d (s14-divider-template-denominator acl2::tp-index member-equal)
                   (acl2::tp-read acl2::tp-get acl2::tp-args nth))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-all-reached-divider-templates-have-positive-64-bit-denominators
  (let* ((rom (acl2::stories260k-fixed-rom))
         (ram (s14-reached-operand-coordinate-ram pc i j k ell pos tape))
         (d (s14-divider-template-denominator pc (s14-entry-locals i j k ell pos) ram rom tape)))
    (implies (and (member-equal pc *s14-div-sites*)
                  (s14-progress-domain (list 1 0 pc age i j k ell pos limit)))
      (and (posp d) (unsigned-byte-p 64 d))))
  :hints (("Goal"
    :use (s14-reached-live-variable-divider-cursor-supplies-the-source-width
          (:instance s14-immediate-divider-template-denominator-is-positive-and-fits
            (rom (acl2::stories260k-fixed-rom)) (locals (s14-entry-locals i j k ell pos))
            (ram (s14-reached-operand-coordinate-ram pc i j k ell pos tape))))
    :in-theory (union-theories '(s14-divider-template-denominator member-equal
         (:e equal) car-cons cdr-cons)
      (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defund s14-divider-source-cursor-agrees (rom prior ref)
  (let ((v (m5d-vg-cursor-view prior)))
    (and (equal v (list 1 0 (nth 2 v) (nth 3 v) (nth 4 v) (nth 5 v) (nth 6 v)
                         (nth 7 v) (nth 8 v) (nth 9 v)))
         (s14-progress-domain v)
         (acl2::m5d-engine-valid rom ref)
         (equal (acl2::m5d-reference-cursor ref) (acl2::m5d-logical-cursor v))
         (equal (len (acl2::tp-get :tape ref)) (1+ (nth 9 v))))))

(local
 (defthmd s14-running-divider-alignment-supplies-the-original-cursor-and-tape-count
   (implies (s14-divider-source-cursor-agrees rom prior ref)
     (let* ((v (m5d-vg-cursor-view prior))
            (pc (nth 2 v)) (age (nth 3 v)) (i (nth 4 v)) (j (nth 5 v)) (k (nth 6 v))
            (ell (nth 7 v)) (pos (nth 8 v)) (limit (nth 9 v)))
       (and (equal v (list 1 0 pc age i j k ell pos limit))
            (s14-progress-domain v)
            (acl2::m5d-engine-valid rom ref)
            (acl2::m5d-live-coordinate-p pc age i j k ell pos limit)
            (equal (acl2::m5d-reference-cursor ref) (acl2::m5d-logical-cursor v))
            (equal (len (acl2::tp-get :tape ref)) (1+ limit)))))
   :hints (("Goal"
     :use ((:instance m5d-running-hardware-has-the-source-coordinate
             (pc (nth 2 (m5d-vg-cursor-view prior))) (age (nth 3 (m5d-vg-cursor-view prior)))
             (i (nth 4 (m5d-vg-cursor-view prior))) (j (nth 5 (m5d-vg-cursor-view prior)))
             (k (nth 6 (m5d-vg-cursor-view prior))) (ell (nth 7 (m5d-vg-cursor-view prior)))
             (pos (nth 8 (m5d-vg-cursor-view prior))) (limit (nth 9 (m5d-vg-cursor-view prior)))))
     :in-theory (union-theories '(s14-divider-source-cursor-agrees)
       (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-original-reached-divider-transaction-has-a-positive-64-bit-denominator
  (let* ((rom (acl2::stories260k-fixed-rom))
         (ref (car (acl2::m5d-reference-cache-shadows-through
                    history 1 rom (acl2::tp-reset) nil nil)))
         (v (m5d-vg-cursor-view prior))
         (d (s14-divider-transaction-denominator (acl2::m5d-inflight rom ref))))
    (implies (and (s14-divider-source-cursor-agrees rom prior ref)
                  (equal (acl2::m5ds-phase pins ref) :run)
                  (member-equal (nth 2 v) *s14-div-sites*))
      (and (posp d) (unsigned-byte-p 64 d))))
  :hints (("Goal"
    :use ((:instance s14-running-divider-alignment-supplies-the-original-cursor-and-tape-count
            (rom (acl2::stories260k-fixed-rom))
            (ref (car (acl2::m5d-reference-cache-shadows-through history 1
                  (acl2::stories260k-fixed-rom) (acl2::tp-reset) nil nil))))
          (:instance acl2::m5d-every-original-reached-operation-uses-the-fitted-position-layer-and-block-prefix
            (acl2::history history) (acl2::edge 1) (acl2::rom (acl2::stories260k-fixed-rom))
            (acl2::pc (nth 2 (m5d-vg-cursor-view prior)))
            (acl2::age (nth 3 (m5d-vg-cursor-view prior)))
            (acl2::i (nth 4 (m5d-vg-cursor-view prior)))
            (acl2::j (nth 5 (m5d-vg-cursor-view prior)))
            (acl2::k (nth 6 (m5d-vg-cursor-view prior)))
            (acl2::ell (nth 7 (m5d-vg-cursor-view prior)))
            (acl2::pos (nth 8 (m5d-vg-cursor-view prior)))
            (acl2::limit (nth 9 (m5d-vg-cursor-view prior))))
          (:instance s14-original-divider-transaction-selects-the-fitted-template-denominator
            (pc (nth 2 (m5d-vg-cursor-view prior)))
            (age (nth 3 (m5d-vg-cursor-view prior)))
            (i (nth 4 (m5d-vg-cursor-view prior)))
            (j (nth 5 (m5d-vg-cursor-view prior)))
            (k (nth 6 (m5d-vg-cursor-view prior)))
            (ell (nth 7 (m5d-vg-cursor-view prior)))
            (pos (nth 8 (m5d-vg-cursor-view prior)))
            (limit (nth 9 (m5d-vg-cursor-view prior)))
            (ram (s14-reached-operand-coordinate-ram
                   (nth 2 (m5d-vg-cursor-view prior)) (nth 4 (m5d-vg-cursor-view prior))
                   (nth 5 (m5d-vg-cursor-view prior)) (nth 6 (m5d-vg-cursor-view prior))
                   (nth 7 (m5d-vg-cursor-view prior)) (nth 8 (m5d-vg-cursor-view prior))
                   (acl2::tp-get :tape (car (acl2::m5d-reference-cache-shadows-through history 1
                         (acl2::stories260k-fixed-rom) (acl2::tp-reset) nil nil)))))
            (tape (acl2::tp-get :tape (car (acl2::m5d-reference-cache-shadows-through history 1
                         (acl2::stories260k-fixed-rom) (acl2::tp-reset) nil nil)))) (rom (acl2::stories260k-fixed-rom)))
          (:instance s14-all-reached-divider-templates-have-positive-64-bit-denominators
            (pc (nth 2 (m5d-vg-cursor-view prior)))
            (age (nth 3 (m5d-vg-cursor-view prior)))
            (i (nth 4 (m5d-vg-cursor-view prior)))
            (j (nth 5 (m5d-vg-cursor-view prior)))
            (k (nth 6 (m5d-vg-cursor-view prior)))
            (ell (nth 7 (m5d-vg-cursor-view prior)))
            (pos (nth 8 (m5d-vg-cursor-view prior)))
            (limit (nth 9 (m5d-vg-cursor-view prior)))
            (tape (acl2::tp-get :tape (car (acl2::m5d-reference-cache-shadows-through history 1
                         (acl2::stories260k-fixed-rom) (acl2::tp-reset) nil nil))))))
    :in-theory (union-theories '(acl2::m5d-cursor-transaction s14-reached-operand-coordinate-ram)
      (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(local
 (defthmd s14-divider-intake-catalog-has-a-divide-role
   (implies (member-equal pc *s14-div-sites*)
     (and (natp pc) (< pc 104)
          (equal (car (nth pc *s14-native-observer-roles*)) :div)
          (equal (car (nth pc *s14-pc-insns*)) :div)))
   :hints (("Goal"
     :in-theory (union-theories '(member-equal (:e nth) (:e natp) (:e <)
          (:e equal) (:e endp) (:e car) car-cons cdr-cons)
       (theory 'minimal-theory))
     :do-not-induct t))))

(local
 (defthmd s14-divider-intake-selects-the-packed-second-operand
   (let* ((roles (cadr (nth pc *s14-native-observer-roles*)))
          (values (s14-fast-role-values roles (s14-fast-age-two-payload env))))
     (implies (member-equal pc *s14-div-sites*)
       (equal (svex-eval (s14-fitted-selected-source-expression pc 10) env)
              (loghead 64 (nth 1 values)))))
   :hints (("Goal"
     :use (s14-divider-intake-catalog-has-a-divide-role
           s14-fast-age-two-payload-has-the-declared-width
           (:instance s14-every-physical-issue-payload-refines-the-routed-operands
             (payload (s14-fast-age-two-payload env)))
           (:instance s14-fitted-source-expressions-evaluate-the-routed-data (group 10)))
     :in-theory (union-theories '(s14-native-site-payload-refines s14-physical-issued-payload-ok
          s14-physical-issue-source-domain s14-probe-arity s14-iterative-root-site-p
          (:e <) (:e equal) (:e member-eq) (:e len) (:e nth) (:e natp)
          (:e car) (:e cdr) member-equal (:e binary-append) (:e endp) car-cons cdr-cons)
       (theory 'minimal-theory))
     :do-not-induct t))))

(local
 (defthmd s14-divider-second-argument-is-encoded-in-the-matched-value-vector
   (implies (equal values (s14-intake-argument-values args))
     (equal (loghead 64 (nth 1 values)) (loghead 64 (cadadr args))))
   :hints (("Goal"
     :use ((:instance s14-intake-argument-value-at-position (n 1)))
     :expand ((nth 1 args) (nth 0 (cdr args)))
     :in-theory (enable nth)
     :do-not-induct t))))

(defthmd s14-divider-intake-delivers-the-encoded-original-denominator
  (let* ((issue (s14-intake-age-two-state prior rx0 rx1))
         (env (s14-public-native-base 1 rx2 issue))
         (locals (s14-entry-locals i j k ell pos))
         (d (s14-divider-template-denominator pc locals ram rom tape)))
    (implies (and (member-equal pc *s14-div-sites*)
                  (equal (svex-eval (s14-intake-iterative-live-data-guard pc) env) 1)
                  (s14-intake-transaction-prefix-p prior rx0 rx1 rx2 pc i j k ell pos limit ram rom tape))
      (equal (svex-eval (s14-fitted-divider-request-denominator) env)
             (loghead 64 d))))
  :hints (("Goal"
    :use (s14-divider-catalog-instructions-are-divides
          s14-intake-original-transaction-values-at-the-fitted-age-two-inputs
          s14-fitted-divider-request-denominator-is-the-writeback-sampled-operand
          (:instance s14-divider-second-argument-is-encoded-in-the-matched-value-vector
            (values (s14-fast-role-values
                      (cadr (nth pc *s14-native-observer-roles*))
                      (s14-fast-age-two-payload
                        (s14-public-native-base 1 rx2 (s14-intake-age-two-state prior rx0 rx1)))))
            (args (cadr (acl2::tp-transaction
                          (list (nth pc *s14-pc-insns*) (s14-entry-locals i j k ell pos))
                          ram rom tape))))
          (:instance s14-divider-intake-selects-the-packed-second-operand
            (env (s14-public-native-base 1 rx2 (s14-intake-age-two-state prior rx0 rx1))))
          (:instance s14-intake-fitted-iterative-request-selects-its-age-two-source
            (numeratorp nil)
            (env (s14-public-native-base 1 rx2 (s14-intake-age-two-state prior rx0 rx1)))))
    :in-theory (union-theories '(s14-divider-template-denominator s14-intake-iterative-port
         s14-iterative-request-denominator s14-intake-argument-value-at-position acl2::tp-transaction
         nth (:e nth) (:e equal) (:e zp) (:e binary-+) car-cons cdr-cons)
      (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(local
 (defthmd s14-live-divider-intake-uses-the-actual-original-transaction-argument
   (let* ((issue (s14-intake-age-two-state prior rx0 rx1))
          (v (m5d-vg-cursor-view issue)) (pc (nth 2 v)) (age (nth 3 v))
          (i (nth 4 v)) (j (nth 5 v)) (k (nth 6 v)) (ell (nth 7 v)) (pos (nth 8 v))
          (tape (acl2::tp-get :tape ref)) (ram (acl2::tp-get :ram ref)))
     (implies (and (s14-divider-source-cursor-agrees rom issue ref)
                   (equal (acl2::m5ds-phase (list 1 rx2) ref) :run)
                   (member-equal pc *s14-div-sites*))
       (and (equal (s14-divider-transaction-denominator (acl2::m5d-inflight rom ref))
                   (s14-divider-template-denominator pc (s14-entry-locals i j k ell pos) ram rom tape))
            (implies (equal age 2)
              (equal (acl2::tp-get :txn ref) (acl2::m5d-inflight rom ref))))))
   :hints (("Goal"
     :use ((:instance s14-running-divider-alignment-supplies-the-original-cursor-and-tape-count
             (prior (s14-intake-age-two-state prior rx0 rx1)))
           (:instance acl2::m5ds-the-live-pipeline-transaction-is-the-original-decoded-cursor-operation
             (acl2::rom rom) (acl2::ref ref)
             (acl2::pc (nth 2 (m5d-vg-cursor-view (s14-intake-age-two-state prior rx0 rx1))))
             (acl2::age (nth 3 (m5d-vg-cursor-view (s14-intake-age-two-state prior rx0 rx1))))
             (acl2::i (nth 4 (m5d-vg-cursor-view (s14-intake-age-two-state prior rx0 rx1))))
             (acl2::j (nth 5 (m5d-vg-cursor-view (s14-intake-age-two-state prior rx0 rx1))))
             (acl2::k (nth 6 (m5d-vg-cursor-view (s14-intake-age-two-state prior rx0 rx1))))
             (acl2::ell (nth 7 (m5d-vg-cursor-view (s14-intake-age-two-state prior rx0 rx1))))
             (acl2::pos (nth 8 (m5d-vg-cursor-view (s14-intake-age-two-state prior rx0 rx1))))
             (acl2::limit (nth 9 (m5d-vg-cursor-view (s14-intake-age-two-state prior rx0 rx1)))))
           (:instance s14-original-divider-transaction-selects-the-fitted-template-denominator
             (pc (nth 2 (m5d-vg-cursor-view (s14-intake-age-two-state prior rx0 rx1))))
             (age (nth 3 (m5d-vg-cursor-view (s14-intake-age-two-state prior rx0 rx1))))
             (i (nth 4 (m5d-vg-cursor-view (s14-intake-age-two-state prior rx0 rx1))))
             (j (nth 5 (m5d-vg-cursor-view (s14-intake-age-two-state prior rx0 rx1))))
             (k (nth 6 (m5d-vg-cursor-view (s14-intake-age-two-state prior rx0 rx1))))
             (ell (nth 7 (m5d-vg-cursor-view (s14-intake-age-two-state prior rx0 rx1))))
             (pos (nth 8 (m5d-vg-cursor-view (s14-intake-age-two-state prior rx0 rx1))))
             (limit (nth 9 (m5d-vg-cursor-view (s14-intake-age-two-state prior rx0 rx1))))
             (ram (acl2::tp-get :ram ref)) (tape (acl2::tp-get :tape ref))))
     :in-theory (union-theories '(acl2::m5d-engine-valid (:e nfix) (:e zp))
       (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

; Use the two actual released fetch edges and the reached original service
; prefix. The intake cut is supplied by the shared selected-fetch proof.
(defthmd s14-reached-fitted-divider-request-samples-the-positive-original-denominator
  (let* ((rom (acl2::stories260k-fixed-rom))
         (ref (car (acl2::m5d-reference-cache-shadows-through
                    history 1 rom (acl2::tp-reset) nil nil)))
         (issue (s14-intake-age-two-state prior rx0 rx1))
         (env (s14-public-native-base 1 rx2 issue))
         (d (s14-divider-transaction-denominator (acl2::m5d-inflight rom ref))))
    (implies (and (member-equal pc *s14-div-sites*)
                  (s14-divider-source-cursor-agrees rom issue ref)
                  (equal (acl2::m5ds-phase (list 1 rx2) ref) :run)
                  (equal (svex-eval (s14-intake-iterative-live-data-guard pc) env) 1)
                  (s14-intake-transaction-prefix-p prior rx0 rx1 rx2 pc i j k ell pos limit
                    (acl2::tp-get :ram ref) rom (acl2::tp-get :tape ref)))
      (and (equal (acl2::tp-get :txn ref) (acl2::m5d-inflight rom ref))
           (equal (svex-eval (s14-fitted-divider-request-denominator) env) d)
           (posp (svex-eval (s14-fitted-divider-request-denominator) env))
           (unsigned-byte-p 64 d)
           (s14-divider-request-denominator-positive env)
           (implies (and (s14-cursor-slow-control-inputs-known env)
                         (s14-divider-status-fault-free-p issue))
             (s14-divider-status-fault-free-p (s14-public-native-high issue 1 rx2))))))
  :hints (("Goal"
    :use (s14-intake-legal-released-prefix-reaches-the-actual-issue-view
          (:instance s14-positive-fitted-divider-requests-preserve-zero-and-response-fault-low
            (prior (s14-intake-age-two-state prior rx0 rx1)) (rst 1) (rx rx2))
          (:instance s14-divider-intake-delivers-the-encoded-original-denominator
            (rom (acl2::stories260k-fixed-rom))
            (ram (acl2::tp-get :ram (car (acl2::m5d-reference-cache-shadows-through history 1
                   (acl2::stories260k-fixed-rom) (acl2::tp-reset) nil nil))))
            (tape (acl2::tp-get :tape (car (acl2::m5d-reference-cache-shadows-through history 1
                    (acl2::stories260k-fixed-rom) (acl2::tp-reset) nil nil)))))
          (:instance s14-original-reached-divider-transaction-has-a-positive-64-bit-denominator
            (prior (s14-intake-age-two-state prior rx0 rx1)) (pins (list 1 rx2)))
          (:instance s14-live-divider-intake-uses-the-actual-original-transaction-argument
            (rom (acl2::stories260k-fixed-rom))
            (ref (car (acl2::m5d-reference-cache-shadows-through history 1
                    (acl2::stories260k-fixed-rom) (acl2::tp-reset) nil nil)))))
    :in-theory (union-theories '(s14-intake-transaction-prefix-p
         s14-divider-request-denominator-positive acl2::loghead-identity
         nth (:e nth) (:e zp) (:e binary-+) (:e equal) (:e bitp) car-cons cdr-cons)
      (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
