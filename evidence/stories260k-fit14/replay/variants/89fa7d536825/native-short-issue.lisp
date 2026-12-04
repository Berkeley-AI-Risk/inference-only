(in-package "SV")
(include-book "native-effect-issue-record" :dir :fit14-v2 :uncertified-okp nil :skip-proofs-okp nil
  :defaxioms-okp nil :ttags :all)
(include-book "native-intake-transaction-prefix" :uncertified-okp nil :skip-proofs-okp nil
  :defaxioms-okp nil :ttags :all)
(include-book "native-short-issue-clock" :uncertified-okp nil :skip-proofs-okp nil
  :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))
(local (include-book "ihs/logops-lemmas" :dir :system))
(local (acl2::set-slow-alist-action nil))

(defun s14-short-issue-argument-list-p (args)
  (if (atom args) (equal args nil)
    (and (consp (car args)) (consp (cdar args)) (equal (cddar args) nil)
         (s14-short-issue-argument-list-p (cdr args)))))

; These are the signed domains of the values recovered by the observer.
; The LUT's second word is consumed as an unsigned 64-bit result.
(defund s14-short-issue-arguments-fit-p (class op args)
  (let* ((a (s14-issue-value args 0))
         (b (s14-issue-value args 1))
         (c (s14-issue-value args 2)))
    (and (s14-short-issue-argument-list-p args)
         (case class
           (:fast
            (and (signed-byte-p 64 a)
                 (implies (<= 2 (s14-probe-arity op)) (signed-byte-p 64 b))
                 (implies (eq op :embed) (signed-byte-p 64 c))
                 (implies (eq op :lut) (unsigned-byte-p 64 b))))
           (:trained
            (and (eq op :mac) (signed-byte-p 64 a)
                 (signed-byte-p 10 b) (signed-byte-p 16 c)))
           (:general
            (if (eq op :mul)
                (and (signed-byte-p 47 a) (signed-byte-p 33 b))
              (and (member-eq op '(:mac :msub)) (signed-byte-p 64 a)
                   (signed-byte-p 47 b) (signed-byte-p 33 c))))
           (otherwise nil)))))

(local
 (defthmd s14-short-issue-replacing-an-argument-with-its-value-is-identity
   (implies (and (s14-short-issue-argument-list-p args) (natp index))
     (equal (s14-substitute-native-arg args index (s14-issue-value args index)) args))
   :hints (("Goal" :induct (s14-substitute-native-arg args index (s14-issue-value args index))
     :in-theory (enable s14-short-issue-argument-list-p s14-substitute-native-arg
                        s14-issue-value nth)))))

(local
 (defthmd s14-short-issue-signed-64-round-trip
   (implies (signed-byte-p 64 value)
     (equal (s14-signed-observed 64 (loghead 64 value)) value))
   :hints (("Goal" :in-theory (enable s14-signed-observed)))))

(local
 (defthmd s14-short-issue-trained-A-round-trip
   (implies (signed-byte-p 10 value)
     (equal (s14-signed-observed 27 (loghead 27 (logext 10 value))) value))
   :hints (("Goal" :in-theory (enable s14-signed-observed)))))

(local
 (defthmd s14-short-issue-trained-B-round-trip
   (implies (signed-byte-p 16 value)
     (equal (s14-signed-observed 18 (loghead 18 (logext 16 value))) value))
   :hints (("Goal" :in-theory (enable s14-signed-observed)))))

(local
 (defthmd s14-short-issue-general-B-round-trip
   (implies (signed-byte-p 33 value)
     (equal (s14-signed-observed 33 (loghead 36 (logext 33 value))) value))
   :hints (("Goal" :in-theory (enable s14-signed-observed)))))

(local
 (defthmd s14-short-issue-general-A-reassembles-low47
   (implies (integerp value)
     (equal (loghead 47 (logapp 26 (loghead 26 value)
                          (loghead 27 (logext 21 (logtail 26 value)))))
            (loghead 47 value)))
   :hints (("Goal"
     :use ((:instance acl2::loghead-logapp-loghead-logtail
                      (size 26) (size1 21) (i value)))
     :in-theory (e/d (bitops::loghead-of-logapp-2)
                    (logapp loghead logtail logext bitops::logapp-of-loghead))))))

(local
 (defthmd s14-short-issue-general-A-round-trip
   (implies (signed-byte-p 47 value)
     (equal (logext 47 (logapp 26 (loghead 26 value)
                         (loghead 27 (logext 21 (logtail 26 value)))))
            value))
   :hints (("Goal"
     :use ((:instance bitops::cancel-loghead-under-logext
             (bitops::m 47) (bitops::n 47) (bitops::x value))
           (:instance bitops::cancel-loghead-under-logext
             (bitops::m 47) (bitops::n 47)
             (bitops::x (logapp 26 (loghead 26 value)
                           (loghead 27 (logext 21 (logtail 26 value)))))))
     :in-theory (e/d (s14-short-issue-general-A-reassembles-low47 acl2::logext-identity)
                    (logapp loghead logtail logext bitops::cancel-loghead-under-logext))))))

(local
 (defthmd s14-short-issue-words-are-the-existing-observer-functions
   (implies (consp (s14-short-issue-wires key))
    (equal (s14-short-issue-observed-word key pre post)
          (let ((snapshot (if (cadr key) post pre)))
            (case (car key)
              (:formal (s14-issued-pin-word (caddr key) snapshot))
              (:polarity (s14-combine-contact (caddr key) snapshot))
              (otherwise (s14-issued-connected-word (caddr key) snapshot))))))
   :hints (("Goal"
     :in-theory (union-theories '(s14-short-issue-observed-word s14-short-issue-wires
       s14-issued-pin-word s14-issued-connected-word s14-combine-contact)
       (theory 'minimal-theory))
     :do-not-induct t))))

(local
 (defthmd s14-short-issue-values-have-the-observer-indices
   (equal (nth index (s14-intake-argument-values args)) (s14-issue-value args index))
   :hints (("Goal" :use ((:instance s14-intake-argument-value-at-position (n index)))
     :in-theory (union-theories '(s14-issue-value) (theory 'minimal-theory))
     :do-not-induct t))))

; The fitted data theorem gives the packed result and formal pin words in
; these fixed positions. This predicate expresses those positions using the
; original argument pairs, before consulting the real clock snapshots.
(defun s14-short-issue-argument-encodings-p (class op args routed)
  (let* ((a (s14-issue-value args 0))
         (b (s14-issue-value args 1))
         (c (s14-issue-value args 2))
         (d (s14-issue-value args 3))
         (mul (eq op :mul))
         (dsp-a (if mul a b))
         (dsp-b (if mul b c)))
    (and (equal (nth 9 routed) (loghead 64 a))
         (implies (<= 2 (s14-probe-arity op)) (equal (nth 10 routed) (loghead 64 b)))
         (case class
           (:fast (equal (nth 0 routed) (s14-fast-result op a b c d)))
           (:trained
            (and (equal (nth 2 routed) 0)
                 (equal (nth 1 routed) (loghead 64 a))
                 (equal (nth 7 routed) (loghead 27 (logext 10 b)))
                 (equal (nth 8 routed) (loghead 18 (logext 16 c)))))
           (:general
            (and (equal (nth 2 routed) (if mul 1 0))
                 (implies (not mul) (equal (nth 1 routed) (loghead 64 a)))
                 (equal (nth 3 routed) (loghead 26 dsp-a))
                 (equal (nth 4 routed) (loghead 36 (logext 33 dsp-b)))
                 (equal (nth 5 routed) (loghead 27 (logext 21 (logtail 26 dsp-a))))
                 (equal (nth 6 routed) (loghead 36 (logext 33 dsp-b)))))
           (otherwise nil)))))

(local
 (defthmd s14-short-issue-reached-payload-provides-the-argument-encodings
   (let* ((role-row (nth pc *s14-native-observer-roles*))
          (op (car role-row))
          (class (s14-short-issue-class pc))
          (routed (s14-fast-native-eval (nth pc *s14-fast-native-all-rows*) payload)))
     (implies (and class
                   (s14-native-site-payload-refines pc payload)
                   (equal (s14-fast-role-values (cadr role-row) payload)
                          (s14-intake-argument-values args)))
       (s14-short-issue-argument-encodings-p class op args routed)))
   :hints (("Goal"
     :cases ((eq (car (nth pc *s14-native-observer-roles*)) :mul)
             (eq (car (nth pc *s14-native-observer-roles*)) :msub)
             (eq (car (nth pc *s14-native-observer-roles*)) :mac))
     :in-theory (union-theories '(s14-short-issue-argument-encodings-p
       s14-short-issue-class s14-native-site-payload-refines s14-physical-issued-payload-ok
       s14-short-issue-values-have-the-observer-indices member-equal (:e equal)
       car-cons cdr-cons)
       (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthm s14-short-issue-fast-result-is-a-natural-word
   (natp (s14-fast-result op a b c d))
   :rule-classes :type-prescription
   :hints (("Goal" :in-theory (enable s14-fast-result)))))

(local
 (defthmd s14-short-issue-simple-result-encodes-the-supplemental-argument
   (and (equal (s14-fast-result :embed a b c d) (loghead 64 c))
        (equal (s14-fast-result :lut a b c d) (loghead 64 b)))
   :hints (("Goal" :in-theory (enable s14-fast-result)))))

(defconst *s14-short-issue-modes*
 '((:fast :copy) (:fast :embed) (:fast :lut) (:fast :add) (:fast :sub)
   (:fast :abs) (:fast :sat) (:fast :max) (:fast :sign-select) (:fast :winner)
   (:trained :mac) (:general :mul) (:general :mac) (:general :msub)))

(defun s14-short-issue-mode (pc)
  (list (s14-short-issue-class pc) (car (nth pc *s14-native-observer-roles*))))

(defun s14-short-issue-site-modes-are-supported-p (sites)
  (if (endp sites) t
    (and (s14-short-issue-class (car sites))
         (member-equal (s14-short-issue-mode (car sites)) *s14-short-issue-modes*)
         (s14-short-issue-site-modes-are-supported-p (cdr sites)))))

(local
 (defthmd s14-short-issue-site-mode-is-listed
   (implies (and (member-equal pc sites) (s14-short-issue-site-modes-are-supported-p sites))
     (and (s14-short-issue-class pc)
          (member-equal (s14-short-issue-mode pc) *s14-short-issue-modes*)))
   :hints (("Goal" :induct (s14-short-issue-site-modes-are-supported-p sites)
     :in-theory (union-theories '(s14-short-issue-site-modes-are-supported-p member-equal
       endp car-cons cdr-cons) (theory 'minimal-theory))))))

(local
 (defthmd s14-short-issue-native-word-covers-general-a
   (implies (signed-byte-p 47 x) (signed-byte-p 64 x))
   :rule-classes :forward-chaining
   :hints (("Goal" :in-theory (enable signed-byte-p integer-range-p)))))

(local
 (defthmd s14-short-issue-native-word-covers-general-b
   (implies (signed-byte-p 33 x) (signed-byte-p 64 x))
   :rule-classes :forward-chaining
   :hints (("Goal" :in-theory (enable signed-byte-p integer-range-p)))))

(local
 (defthmd s14-short-issue-native-word-covers-the-trained-coefficient
   (implies (signed-byte-p 10 x) (signed-byte-p 64 x))
   :rule-classes :forward-chaining
   :hints (("Goal" :in-theory (enable signed-byte-p integer-range-p)))))

; Verify each distinct observer case against the original checker and
; reconstruction functions. The row keys and phases are concrete here.
(defun s14-short-issue-mode-proof-events (modes)
  (if (endp modes) nil
    (let* ((class (caar modes))
           (op (cadar modes))
           (name (acl2::packn-pos (list 's14-short-issue- class '- op) 's14-short-issue-mode))
           (round-trips
            (append
             '((:instance s14-short-issue-signed-64-round-trip
                          (value (s14-issue-value args 0))))
             (if (<= 2 (s14-probe-arity op))
                 '((:instance s14-short-issue-signed-64-round-trip
                              (value (s14-issue-value args 1))))
               nil)
             (case class
               (:fast
                (if (eq op :embed)
                    '((:instance s14-short-issue-signed-64-round-trip (value (s14-issue-value args 2))))
                  nil))
               (:trained
                '((:instance s14-short-issue-trained-A-round-trip (value (s14-issue-value args 1)))
                  (:instance s14-short-issue-trained-B-round-trip (value (s14-issue-value args 2)))))
               (otherwise
                `((:instance s14-short-issue-general-A-round-trip
                             (value (s14-issue-value args ,(if (eq op :mul) 0 1))))
                  (:instance s14-short-issue-general-B-round-trip
                             (value (s14-issue-value args ,(if (eq op :mul) 1 2))))))))))
      (cons
       `(local
         (defthmd ,name
           (let ((rows (s14-short-issue-mode-rows ',class ',op)))
             (implies (and (s14-short-issue-argument-encodings-p ',class ',op args routed)
                           (s14-short-issue-arguments-fit-p ',class ',op args)
                           (s14-short-issue-observed-rows-p (strip-cars rows) rows routed pre post))
               (and (equal (s14-native-issued-arguments ',class ',op args pre post) args)
                    (equal (s14-native-issue-differences ',class ',op args pre post) nil)
                    (equal (s14-issue-consumed-code ',class ',op pre) ',op))))
           :hints (("Goal"
             :use ,round-trips
             :in-theory
             (e/d (s14-short-issue-argument-encodings-p s14-short-issue-arguments-fit-p
               s14-short-issue-native-word-covers-general-a
               s14-short-issue-native-word-covers-general-b
               s14-short-issue-native-word-covers-the-trained-coefficient
               s14-short-issue-observed-rows-p s14-short-issue-reference-word
               s14-short-issue-words-are-the-existing-observer-functions
               s14-short-issue-replacing-an-argument-with-its-value-is-identity
               s14-snapshot-classify-strobes
               s14-short-issue-simple-result-encodes-the-supplemental-argument
               s14-check-terminal-aliases s14-issued-field s14-native-issued-arguments
               s14-native-issue-differences s14-issue-consumed-code s14-consumed-combine-op
               s14-combine-selection-good-p)
              (s14-short-issue-observed-word s14-issued-pin-word s14-issued-connected-word
               s14-combine-contact s14-issue-value s14-signed-observed s14-substitute-native-arg
               s14-short-issue-argument-list-p s14-fast-result logapp loghead logtail logext
               bitops::logapp-of-loghead acl2::logext-identity our-logext-identity
               signed-byte-p unsigned-byte-p fty::logext-of-logapp-above
               bitops::cancel-loghead-under-logext))
             ,@(and (eq class :fast) '(:do-not '(preprocess))) :do-not-induct t))))
       (s14-short-issue-mode-proof-events (cdr modes))))))

(make-event (cons 'progn (s14-short-issue-mode-proof-events *s14-short-issue-modes*)))

(local
 (defthmd s14-short-issue-mode-pair-equality
   (equal (equal (list class op) pair)
          (and (consp pair) (consp (cdr pair)) (not (cddr pair))
               (equal class (car pair)) (equal op (cadr pair))))
   :hints (("Goal" :cases ((consp pair) (consp (cdr pair)))))))

(defun s14-short-issue-mode-cases (modes)
  (if (endp modes) nil
    (cons `(and (equal class ',(caar modes)) (equal op ',(cadar modes)))
          (s14-short-issue-mode-cases (cdr modes)))))

(defun s14-short-issue-mode-proof-names (modes)
  (if (endp modes) nil
    (cons (acl2::packn-pos (list 's14-short-issue- (caar modes) '- (cadar modes)) 's14-short-issue-mode)
          (s14-short-issue-mode-proof-names (cdr modes)))))

(make-event
 (value
  `(local
    (defthmd s14-short-issue-original-observer-checks-all-modes
      (let ((rows (s14-short-issue-mode-rows class op)))
        (implies (and (member-equal (list class op) *s14-short-issue-modes*)
                      (s14-short-issue-argument-encodings-p class op args routed)
                      (s14-short-issue-arguments-fit-p class op args)
                      (s14-short-issue-observed-rows-p (strip-cars rows) rows routed pre post))
          (and (equal (s14-native-issued-arguments class op args pre post) args)
               (equal (s14-native-issue-differences class op args pre post) nil)
               (equal (s14-issue-consumed-code class op pre) op))))
      :hints (("Goal"
        :cases ,(s14-short-issue-mode-cases *s14-short-issue-modes*)
        :in-theory (union-theories '(member-equal s14-short-issue-mode-pair-equality
          ,@(s14-short-issue-mode-proof-names *s14-short-issue-modes*)
          (:e endp) (:e equal) (:e consp) (:e car) (:e cdr) car-cons cdr-cons)
                                   (theory 'minimal-theory))
        :do-not '(preprocess) :do-not-induct t))))))

(defthmd s14-short-issue-checked-rows-reproduce-the-consumed-arguments
  (let* ((role-row (nth pc *s14-native-observer-roles*))
         (op (car role-row))
         (class (s14-short-issue-class pc))
         (routed (s14-fast-native-eval (nth pc *s14-fast-native-all-rows*) payload))
         (rows (s14-short-issue-contact-rows pc)))
    (implies (and (member-equal pc *s14-short-issue-sites*)
                  (s14-native-site-payload-refines pc payload)
                  (equal (s14-fast-role-values (cadr role-row) payload)
                         (s14-intake-argument-values args))
                  (s14-short-issue-arguments-fit-p class op args)
                  (s14-short-issue-observed-rows-p (strip-cars rows) rows routed pre post))
      (and (equal (s14-native-issued-arguments class op args pre post) args)
           (equal (s14-native-issue-differences class op args pre post) nil)
           (equal (s14-issue-consumed-code class op pre) op))))
  :hints (("Goal"
    :use ((:instance s14-short-issue-site-mode-is-listed (sites *s14-short-issue-sites*))
          s14-short-issue-reached-payload-provides-the-argument-encodings
          (:instance s14-short-issue-original-observer-checks-all-modes
                     (class (s14-short-issue-class pc))
                     (op (car (nth pc *s14-native-observer-roles*)))
                     (routed (s14-fast-native-eval (nth pc *s14-fast-native-all-rows*) payload))))
    :in-theory (union-theories '(s14-short-issue-mode s14-short-issue-contact-rows
      (:e s14-short-issue-site-modes-are-supported-p) (:e member-equal))
      (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(assert-event
 (and (equal (len *s14-simple-sites*) 50)
      (equal (len *s14-intake-product-sites*) 34)
      (subsetp-equal *s14-simple-sites* *s14-short-issue-sites*)
      (subsetp-equal *s14-intake-product-sites* *s14-short-issue-sites*)
      (not (intersection-equal *s14-simple-sites* *s14-intake-product-sites*))))

(defun s14-short-issue-site-table-agrees-p (sites)
  (if (endp sites) t
    (let* ((pc (car sites))
           (class (s14-short-issue-class pc))
           (op (s14-issue-fitted-code pc)))
      (and (natp pc) (< pc 104)
           (member-eq class '(:fast :general :trained))
           (equal class (s14-ordinary-approved-engine pc))
           (equal op (car (nth pc *s14-pc-insns*)))
           (s14-short-issue-site-table-agrees-p (cdr sites))))))

(assert-event (s14-short-issue-site-table-agrees-p *s14-short-issue-sites*))

(local
 (defthmd s14-short-issue-listed-site-agrees-with-the-actual-observer
   (implies (and (member-equal pc sites) (s14-short-issue-site-table-agrees-p sites))
     (and (natp pc) (< pc 104)
          (member-eq (s14-short-issue-class pc) '(:fast :general :trained))
          (equal (s14-ordinary-approved-engine pc) (s14-short-issue-class pc))
          (equal (s14-issue-fitted-code pc) (car (nth pc *s14-pc-insns*)))))
   :hints (("Goal" :induct (len sites)
     :in-theory (union-theories '((:induction len) s14-short-issue-site-table-agrees-p
       endp member-equal car-cons cdr-cons) (theory 'minimal-theory))))))

(defthmd s14-short-issue-sites-use-the-original-operation-and-class
  (implies (member-equal pc *s14-short-issue-sites*)
    (and (natp pc) (< pc 104)
         (member-eq (s14-short-issue-class pc) '(:fast :general :trained))
         (equal (s14-ordinary-approved-engine pc) (s14-short-issue-class pc))
         (equal (s14-issue-fitted-code pc) (car (nth pc *s14-pc-insns*)))))
  :hints (("Goal"
    :use ((:instance s14-short-issue-listed-site-agrees-with-the-actual-observer
                     (sites *s14-short-issue-sites*)))
    :in-theory (union-theories '((:e s14-short-issue-site-table-agrees-p))
                               (theory 'minimal-theory))
    :do-not-induct t)))

(defthmd s14-short-issue-the-actual-edge-consumes-the-checked-routed-arguments
  (let* ((env (s14-public-native-base 1 rx prior))
         (payload (s14-fast-age-two-payload env))
         (pre (s14-public-native-pre prior 1 rx))
         (post (s14-public-native-post prior 1 rx))
         (class (s14-ordinary-approved-engine pc))
         (op (s14-issue-fitted-code pc)))
    (implies (and (bitp rx) (member-equal pc *s14-short-issue-sites*)
                  (equal (svex-eval (s14-short-issue-live-guard pc) env) 1)
                  (s14-physical-issue-source-domain pc payload)
                  (equal (s14-fast-role-values (cadr (nth pc *s14-native-observer-roles*)) payload)
                         (s14-intake-argument-values args))
                  (s14-short-issue-arguments-fit-p class op args))
      (and (equal (s14-native-issued-arguments class op args pre post) args)
           (equal (s14-native-issue-differences class op args pre post) nil)
           (equal (s14-issue-consumed-code class op pre) op))))
  :hints (("Goal"
    :use (s14-short-issue-sites-use-the-original-operation-and-class
          s14-short-issue-the-real-clock-matches-all-checked-observer-rows
          (:instance s14-fast-age-two-payload-has-the-declared-width
             (env (s14-public-native-base 1 rx prior)))
          (:instance s14-every-physical-issue-payload-refines-the-routed-operands
             (payload (s14-fast-age-two-payload (s14-public-native-base 1 rx prior))))
          (:instance s14-short-issue-checked-rows-reproduce-the-consumed-arguments
             (payload (s14-fast-age-two-payload (s14-public-native-base 1 rx prior)))
             (pre (s14-public-native-pre prior 1 rx)) (post (s14-public-native-post prior 1 rx))))
    :in-theory (union-theories '(s14-short-issue-routed-words s14-issue-fitted-code)
                               (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-short-issue-after-the-two-fetches-consumes-the-original-transaction
  (let* ((issue (s14-intake-age-two-state prior rx0 rx1))
         (env (s14-public-native-base 1 rx2 issue))
         (payload (s14-fast-age-two-payload env))
         (pre (s14-public-native-pre issue 1 rx2))
         (post (s14-public-native-post issue 1 rx2))
         (decoded (list (nth pc *s14-pc-insns*) (s14-entry-locals i j k ell pos)))
         (args (cadr (acl2::tp-transaction decoded ram rom tape)))
         (class (s14-ordinary-approved-engine pc))
         (op (s14-issue-fitted-code pc)))
    (implies (and (member-equal pc *s14-short-issue-sites*)
                  (s14-intake-transaction-prefix-p prior rx0 rx1 rx2 pc i j k ell pos limit ram rom tape)
                  (equal (svex-eval (s14-short-issue-live-guard pc) env) 1)
                  (s14-physical-issue-source-domain pc payload)
                  (s14-short-issue-arguments-fit-p class op args))
      (and (equal (s14-native-issued-arguments class op args pre post) args)
           (equal (s14-native-issue-differences class op args pre post) nil)
           (equal (s14-issue-consumed-code class op pre) op))))
  :hints (("Goal"
    :use (s14-intake-original-transaction-values-at-the-fitted-age-two-inputs
          s14-intake-legal-released-prefix-reaches-the-actual-issue-view
          (:instance s14-short-issue-the-actual-edge-consumes-the-checked-routed-arguments
             (prior (s14-intake-age-two-state prior rx0 rx1)) (rx rx2)
             (args (cadr (acl2::tp-transaction
                           (list (nth pc *s14-pc-insns*) (s14-entry-locals i j k ell pos))
                           ram rom tape)))))
    :in-theory (union-theories '(s14-intake-transaction-prefix-p)
                               (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
