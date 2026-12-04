(in-package "SV")

(include-book "native-intake-ordinary-q" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "routed-simple-m1" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "routed-product-m1" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "observer-read-order" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))
(local (include-book "ihs/quotient-remainder-lemmas" :dir :system))

(defconst *s14-intake-product-sites*
  (s14-m1-opcode-sites *s14-pc-insns* 0 '(:mul :mac :msub)))

(assert-event (and (equal (len *s14-simple-sites*) 50)
                   (equal (len *s14-intake-product-sites*) 34)))

(defund s14-intake-capture-rows (prior rx)
  (mv-let (next pre post) (s14-native-observed-rise prior (list 1 rx))
    (declare (ignore next))
    (s14-active-physical-rows acl2::*s14-native-event-lanes* 0 nil pre post)))

(defund s14-intake-ordered-rows (pc prior rx)
  (s14-order-physical-reads (cadr (nth pc *s14-native-observer-roles*))
                            (s14-intake-capture-rows prior rx)))

(defund s14-intake-history-addresses (pc prior rx0 rx1)
  (let ((middle (s14-public-native-high prior 1 rx0)))
    (append (s14-address-history (s14-intake-ordered-rows pc prior rx0))
            (s14-address-history (s14-intake-ordered-rows pc middle rx1)))))

(defun s14-intake-argument-values (arguments)
  (if (endp arguments) nil
    (cons (cadar arguments) (s14-intake-argument-values (cdr arguments)))))

(defund s14-intake-ordinarily-signed-role-p (role)
  (member-eq role *s14-effect-banks*))

(defthmd s14-intake-ordinary-payload-operand-is-the-signed-retained-q
  (let* ((env (s14-public-native-base 1 rx prior))
         (word (s14-intake-read-response bank prior))
         (width (s14-ordinary-source-width bank)))
    (implies (and (s14-intake-ordinarily-signed-role-p bank) (unsigned-byte-p width word))
             (equal (s14-fast-role-value bank (s14-fast-age-two-payload env))
                    (logext width word))))
  :hints (("Goal"
           :use (s14-intake-arithmetic-source-reads-the-ordinary-response-register
                 (:instance s14-intake-packed-source-field-is-the-fitted-contact
                            (field (s14-intake-ordinary-field bank))
                            (env (s14-public-native-base 1 rx prior))))
           :in-theory (union-theories
                       '(s14-intake-ordinarily-signed-role-p s14-fast-role-value
                         s14-role-name s14-intake-ordinary-field s14-ordinary-source-width
                         s14-delivery-packed-field-layout member-equal assoc-equal
                         acl2::loghead-identity unsigned-byte-p integer-range-p
                         (:e equal) (:e integerp) (:e endp)
                         (:e nth) (:e consp) car-cons cdr-cons ifix)
                       (theory 'minimal-theory))
           :do-not-induct t)))

(defthmd s14-intake-ordinary-argument-arrives-at-the-age-two-payload
  (let* ((issue (s14-intake-age-two-state prior rx0 rx1))
         (env (s14-public-native-base 1 rx2 issue)))
    (implies (and (s14-intake-ordinarily-signed-role-p bank)
                  (s14-intake-ordinary-argument-p bank phase prior rx0 rx1 value))
             (equal (s14-fast-role-value bank (s14-fast-age-two-payload env)) value)))
  :hints (("Goal"
           :use ((:instance s14-intake-ordinary-payload-operand-is-the-signed-retained-q
                            (prior (s14-intake-age-two-state prior rx0 rx1)) (rx rx2))
                 s14-intake-original-signed-value-is-in-the-physical-age-two-response
                 (:instance s14-intake-either-real-fetch-retains-the-selected-response-at-issue
                            (source (loghead (s14-ordinary-source-width bank) value)))
                 (:instance bitops::unsigned-byte-p-of-loghead
                            (bitops::size1 (s14-ordinary-source-width bank))
                            (bitops::size (s14-ordinary-source-width bank))
                            (bitops::i value)))
           :in-theory (union-theories
                       '(s14-intake-ordinary-argument-p posp natp nfix
                         bitops::unsigned-byte-p-of-loghead)
                       (theory 'minimal-theory))
           :do-not-induct t)))

; These ports have distinct primitive responses and selection equations.
; The weight ROM response can pass through the fitted weight register on
; the second edge. The other age-zero ports must hold their selected value.
(defund s14-intake-special-source-p (role phase prior rx0 rx1 rx2 value)
  (let* ((middle (s14-public-native-high prior 1 rx0))
         (issue (s14-intake-age-two-state prior rx0 rx1))
         (holdp (and (equal phase 0) (not (eq role :weights))))
         (at-capture (s14-public-native-base 1 (if holdp rx1 rx2)
                                              (if holdp middle issue)))
         (at-issue (s14-public-native-base 1 rx2 issue)))
    (and (member-eq role '(:tape :weights :rotary :kc :vc :exp))
         (equal (svex-eval (s14-fast-source-ready role) at-capture) 1)
         (equal (svex-eval (s14-fast-source-ready role) at-issue) 1)
         (equal (s14-fast-role-value role (s14-fast-age-two-payload at-capture)) value)
         (implies holdp
                  (equal (s14-fast-role-value role (s14-fast-age-two-payload at-issue))
                         (s14-fast-role-value role (s14-fast-age-two-payload at-capture)))))))

(defun s14-intake-argument-p (role argument reads0 reads1 prior rx0 rx1 rx2)
  (let* ((bank (s14-role-name role))
         (first (assoc-eq bank reads0))
         (row (or first (assoc-eq bank reads1)))
         (phase (if first 0 1))
         (value (cadr argument)))
    (and (symbolp bank)
         (if (eq bank :immediate)
             (and (eq (car argument) :immediate)
                  (equal (svex-eval (s14-fast-source-ready role)
                                    (s14-public-native-base
                                      1 rx2 (s14-intake-age-two-state prior rx0 rx1))) 1)
                  (equal (s14-fast-role-value
                          role (s14-fast-age-two-payload
                                (s14-public-native-base 1 rx2
                                  (s14-intake-age-two-state prior rx0 rx1))))
                         value))
           (and row
                (equal (nth 2 row) (car argument))
                (equal (nth 3 row) value)
                (if (s14-intake-ordinarily-signed-role-p bank)
                    (s14-intake-ordinary-argument-p bank phase prior rx0 rx1 value)
                  (s14-intake-special-source-p bank phase prior rx0 rx1 rx2 value)))))))

(defun s14-intake-arguments-p (roles args reads0 reads1 prior rx0 rx1 rx2)
  (if (endp roles) (endp args)
    (and (consp args)
         (s14-intake-argument-p (car roles) (car args) reads0 reads1 prior rx0 rx1 rx2)
         (s14-intake-arguments-p (cdr roles) (cdr args) reads0 reads1 prior rx0 rx1 rx2))))

(defund s14-intake-transaction-prefix-p (prior rx0 rx1 rx2 pc i j k ell pos limit ram rom tape)
  (let* ((middle (s14-public-native-high prior 1 rx0))
         (roles (cadr (nth pc *s14-native-observer-roles*)))
         (decoded (list (nth pc *s14-pc-insns*) (s14-entry-locals i j k ell pos)))
         (args (cadr (acl2::tp-transaction decoded ram rom tape))))
    (and (s14-intake-prefix-p prior rx0 rx1 rx2 pc i j k ell pos limit)
         (s14-intake-arguments-p roles args (s14-intake-ordered-rows pc prior rx0)
                                (s14-intake-ordered-rows pc middle rx1) prior rx0 rx1 rx2))))

(local (defthmd s14-intake-nonimmediate-role-is-its-own-bank
  (implies (and (symbolp (s14-role-name role))
                (not (equal (s14-role-name role) :immediate)))
           (equal (s14-fast-role-value role payload)
                  (s14-fast-role-value (s14-role-name role) payload)))
  :hints (("Goal"
           :in-theory (e/d (s14-role-name s14-fast-role-value)
                           (s14-fast-source-word logext svex-eval s14-intake-special-source-p
                            s14-intake-ordinarily-signed-role-p))
           :do-not-induct t))))

(local (defthmd s14-intake-one-argument-reaches-its-arithmetic-field
  (let* ((issue (s14-intake-age-two-state prior rx0 rx1))
         (payload (s14-fast-age-two-payload (s14-public-native-base 1 rx2 issue))))
    (implies (s14-intake-argument-p role argument reads0 reads1 prior rx0 rx1 rx2)
             (equal (s14-fast-role-value role payload) (cadr argument))))
  :hints (("Goal"
           :use ((:instance s14-intake-ordinary-argument-arrives-at-the-age-two-payload
                            (bank (s14-role-name role))
                            (phase (if (assoc-eq (s14-role-name role) reads0) 0 1)) (value (cadr argument)))
                 (:instance s14-intake-nonimmediate-role-is-its-own-bank
                            (payload (s14-fast-age-two-payload
                                      (s14-public-native-base 1 rx2 (s14-intake-age-two-state prior rx0 rx1))))))
           :in-theory (union-theories
                       '(s14-intake-argument-p s14-intake-special-source-p (:e equal))
                       (theory 'minimal-theory))
           :do-not-induct t))))

(defthmd s14-intake-read-arguments-reach-all-registered-arithmetic-fields
  (let* ((issue (s14-intake-age-two-state prior rx0 rx1))
         (payload (s14-fast-age-two-payload (s14-public-native-base 1 rx2 issue))))
    (implies (s14-intake-arguments-p roles args reads0 reads1 prior rx0 rx1 rx2)
             (equal (s14-fast-role-values roles payload) (s14-intake-argument-values args))))
  :hints (("Goal"
           :induct (s14-intake-arguments-p roles args reads0 reads1 prior rx0 rx1 rx2)
           :in-theory (union-theories
                       '(s14-intake-arguments-p s14-fast-role-values s14-intake-argument-values
                         s14-intake-one-argument-reaches-its-arithmetic-field
                         endp (:e endp) car-cons cdr-cons)
                       (theory 'minimal-theory)))))

(defthmd s14-intake-original-transaction-values-at-the-fitted-age-two-inputs
  (let* ((roles (cadr (nth pc *s14-native-observer-roles*)))
         (decoded (list (nth pc *s14-pc-insns*) (s14-entry-locals i j k ell pos)))
         (tx (acl2::tp-transaction decoded ram rom tape))
         (issue (s14-intake-age-two-state prior rx0 rx1))
         (payload (s14-fast-age-two-payload (s14-public-native-base 1 rx2 issue))))
    (implies (s14-intake-transaction-prefix-p prior rx0 rx1 rx2 pc i j k ell pos limit ram rom tape)
             (equal (s14-fast-role-values roles payload) (s14-intake-argument-values (cadr tx)))))
  :hints (("Goal"
           :use ((:instance s14-intake-read-arguments-reach-all-registered-arithmetic-fields
                          (roles (cadr (nth pc *s14-native-observer-roles*)))
                          (args (cadr (acl2::tp-transaction
                                       (list (nth pc *s14-pc-insns*) (s14-entry-locals i j k ell pos))
                                       ram rom tape)))
                          (reads0 (s14-intake-ordered-rows pc prior rx0))
                          (reads1 (s14-intake-ordered-rows pc (s14-public-native-high prior 1 rx0) rx1))))
           :in-theory (union-theories '(s14-intake-transaction-prefix-p car-cons cdr-cons)
                                     (theory 'minimal-theory))
           :do-not-induct t)))

(defthmd s14-intake-identical-reference-arguments-use-one-captured-response
  (implies (and (not (eq (s14-role-name role) :immediate))
                (s14-intake-argument-p role argument reads0 reads1 prior rx0 rx1 rx2))
           (s14-intake-arguments-p (list role role) (list argument argument)
                                  reads0 reads1 prior rx0 rx1 rx2))
  :hints (("Goal" :in-theory (union-theories '(s14-intake-arguments-p (:e endp) car-cons cdr-cons)
                                             (theory 'minimal-theory)))))

(defthmd s14-intake-argument-value-at-position
  (equal (nth n (s14-intake-argument-values args)) (cadr (nth n args)))
  :hints (("Goal" :induct (nth n args)
           :in-theory (enable s14-intake-argument-values nth))))

(local (defthmd s14-intake-joining-the-extra-read
  (equal (s14-intake-argument-values (append base (list (list addr value))))
         (append (s14-intake-argument-values base) (list value)))
  :hints (("Goal" :induct (s14-intake-argument-values base)
           :in-theory (enable s14-intake-argument-values)))))

(local (defthmd s14-intake-value-list-has-original-arity
  (equal (len (s14-intake-argument-values args)) (len args))
  :hints (("Goal" :induct (s14-intake-argument-values args)
           :in-theory (enable s14-intake-argument-values)))))

(local (defthm s14-intake-original-argument-count
  (equal (len (acl2::tp-args args locals ram rom tape)) (len args))
  :hints (("Goal" :induct (acl2::tp-args args locals ram rom tape)
           :in-theory (e/d (len acl2::tp-args) (acl2::tp-read acl2::tp-address acl2::tp-index))))))

(local (defthm s14-intake-integer-index
  (integerp (acl2::tp-index arg locals))
  :hints (("Goal" :in-theory (enable acl2::tp-index acl2::integerp-mod)))
  :rule-classes :type-prescription))

(local (defthm s14-intake-integer-reference-read
  (integerp (acl2::tp-read at ram rom tape))
  :hints (("Goal" :in-theory (enable acl2::tp-read)))
  :rule-classes :type-prescription))

(local (defthmd s14-intake-indexed-reference-argument-is-an-integer
  (implies (and (natp n) (< n (len args)))
           (integerp (cadr (nth n (acl2::tp-args args locals ram rom tape)))))
  :hints (("Goal" :induct (nth n args)
           :in-theory (e/d (acl2::tp-args len nth)
                           (acl2::tp-index acl2::tp-read acl2::tp-address))))))

(local (defthmd s14-intake-argument-accessors
  (and (equal (car (s14-intake-argument-values args)) (cadar args))
       (equal (cdr (s14-intake-argument-values args))
              (s14-intake-argument-values (cdr args))))
  :hints (("Goal" :in-theory (enable s14-intake-argument-values)))))

(local (defthmd s14-intake-small-list-positions
  (and (equal (nth 0 xs) (car xs))
       (equal (nth 1 xs) (cadr xs))
       (equal (nth 2 xs) (caddr xs))
       (equal (nth 3 xs) (cadddr xs)))
  :hints (("Goal" :expand ((:free (x) (nth 3 x)) (:free (x) (nth 2 x))
                           (:free (x) (nth 1 x)) (:free (x) (nth 0 x)))))))

(local (defthmd s14-intake-one-or-two-argument-list-shape
  (and (implies (equal (len xs) 1)
                (and (consp xs) (not (consp (cdr xs)))))
       (implies (equal (len xs) 2)
                (and (consp xs) (consp (cdr xs)) (not (consp (cddr xs))))))
  :hints (("Goal" :expand ((len xs) (len (cdr xs)) (len (cddr xs)))
           :in-theory (enable len)
           :do-not-induct t))))

(local (defthmd s14-intake-fast-read-projection-is-the-literal-transaction
  (let* ((op (caar decoded))
         (a (s14-intake-argument-values (cadr (acl2::tp-transaction decoded ram rom tape)))))
    (implies (and (implies (eq op :embed) (equal (len (cddar decoded)) 2))
                  (implies (eq op :lut) (equal (len (cddar decoded)) 1)))
             (equal (s14-simple-four-words a) (s14-simple-m1-transaction-reads decoded ram rom tape))))
  :hints (("Goal" :cases ((eq (caar decoded) :embed) (eq (caar decoded) :lut))
           :use ((:instance s14-intake-one-or-two-argument-list-shape
                            (xs (acl2::tp-args (cddar decoded) (cadr decoded) ram rom tape))))
           :in-theory (e/d (acl2::tp-transaction s14-simple-m1-transaction-reads s14-simple-four-words
                            s14-intake-argument-value-at-position s14-intake-small-list-positions
                            s14-intake-argument-accessors
                            s14-intake-joining-the-extra-read
                            s14-intake-original-argument-count
                            s14-intake-value-list-has-original-arity binary-append)
                           (acl2::tp-args acl2::tp-address acl2::tp-read acl2::tp-value))
           :do-not-induct t))))

(local (defthmd s14-intake-fast-special-sites-have-the-fitted-arity
  (let ((ins (nth pc *s14-pc-insns*)))
    (implies (member-equal pc *s14-simple-sites*)
             (and (implies (eq (car ins) :embed) (equal (len (cddr ins)) 2))
                  (implies (eq (car ins) :lut) (equal (len (cddr ins)) 1)))))
  :hints (("Goal"
           :in-theory (union-theories '(member-equal (:e nth) (:e len) (:e equal)
                                       (:e endp) (:e car) (:e cdr) car-cons cdr-cons)
                                     (theory 'minimal-theory))
           :do-not-induct t))))

(defthmd s14-intake-fifty-fast-sites-supply-the-reached-writeback-operand-premise
  (let* ((decoded (list (nth pc *s14-pc-insns*) (s14-entry-locals i j k ell pos)))
         (issue (s14-intake-age-two-state prior rx0 rx1))
         (payload (s14-fast-age-two-payload (s14-public-native-base 1 rx2 issue))))
    (implies (and (member-equal pc *s14-simple-sites*)
                  (s14-intake-transaction-prefix-p prior rx0 rx1 rx2 pc i j k ell pos limit ram rom tape))
             (equal (s14-simple-physical-words pc payload)
                    (s14-simple-m1-transaction-reads decoded ram rom tape))))
  :hints (("Goal"
           :use (s14-intake-original-transaction-values-at-the-fitted-age-two-inputs
                 s14-intake-fast-special-sites-have-the-fitted-arity
                 (:instance s14-intake-fast-read-projection-is-the-literal-transaction
                            (decoded (list (nth pc *s14-pc-insns*) (s14-entry-locals i j k ell pos)))))
           :in-theory (union-theories '(s14-simple-physical-words car-cons cdr-cons)
                                     (theory 'minimal-theory))
           :do-not-induct t)))

(local (defthmd s14-intake-product-projection-is-the-literal-transaction
  (let* ((op (caar decoded))
         (args (acl2::tp-args (cddar decoded) (cadr decoded) ram rom tape))
         (v (s14-intake-argument-values (cadr (acl2::tp-transaction decoded ram rom tape)))))
    (implies (and (member-eq op '(:mul :mac :msub))
                  (equal (len args) (if (eq op :mul) 2 3)))
             (equal (list (ifix (nth 0 v)) (ifix (nth 1 v)) (ifix (nth 2 v)))
                    (s14-m1-multiply-source-words decoded ram rom tape))))
  :hints (("Goal"
           :use ((:instance s14-intake-one-or-two-argument-list-shape
                            (xs (acl2::tp-args (cddar decoded) (cadr decoded) ram rom tape)))
                 (:instance s14-intake-indexed-reference-argument-is-an-integer (n 0)
                            (args (cddar decoded)) (locals (cadr decoded))
                            (ram ram) (rom rom) (tape tape))
                 (:instance s14-intake-indexed-reference-argument-is-an-integer (n 1)
                            (args (cddar decoded)) (locals (cadr decoded))
                            (ram ram) (rom rom) (tape tape))
                 (:instance s14-intake-indexed-reference-argument-is-an-integer (n 2)
                            (args (cddar decoded)) (locals (cadr decoded))
                            (ram ram) (rom rom) (tape tape)))
           :in-theory (e/d (acl2::tp-transaction s14-m1-multiply-source-words
                            s14-intake-argument-value-at-position s14-intake-small-list-positions
                            s14-intake-argument-accessors
                            s14-intake-original-argument-count)
                           (acl2::tp-args acl2::tp-address acl2::tp-read acl2::tp-value))
           :do-not-induct t))))

(local (defthmd s14-intake-product-sites-have-the-fitted-opcode-and-arity
  (let* ((ins (nth pc *s14-pc-insns*)) (op (car ins)))
    (implies (member-equal pc *s14-intake-product-sites*)
             (and (member-eq op '(:mul :mac :msub))
                  (equal (len (cddr ins)) (if (eq op :mul) 2 3)))))
  :hints (("Goal"
           :in-theory (union-theories '(member-equal (:e nth) (:e len) (:e equal)
                                       (:e endp) (:e car) (:e cdr) car-cons cdr-cons)
                                     (theory 'minimal-theory))
           :do-not-induct t))))

(defthmd s14-intake-thirty-four-product-sites-supply-the-reached-writeback-operand-premise
  (let* ((decoded (list (nth pc *s14-pc-insns*) (s14-entry-locals i j k ell pos)))
         (issue (s14-intake-age-two-state prior rx0 rx1))
         (payload (s14-fast-age-two-payload (s14-public-native-base 1 rx2 issue))))
    (implies (and (member-equal pc *s14-intake-product-sites*)
                  (s14-intake-transaction-prefix-p prior rx0 rx1 rx2 pc i j k ell pos limit ram rom tape))
             (equal (s14-genuine-multiply-operands pc payload)
                    (s14-m1-multiply-source-words decoded ram rom tape))))
  :hints (("Goal"
           :use (s14-intake-original-transaction-values-at-the-fitted-age-two-inputs
                 s14-intake-product-sites-have-the-fitted-opcode-and-arity
                 (:instance s14-intake-product-projection-is-the-literal-transaction
                            (decoded (list (nth pc *s14-pc-insns*) (s14-entry-locals i j k ell pos)))))
           :in-theory (union-theories '(s14-genuine-multiply-operands s14-intake-original-argument-count car-cons cdr-cons)
                                     (theory 'minimal-theory))
           :do-not-induct t)))

(defun s14-intake-address-triples-p (history)
  (if (endp history) t
    (and (equal (len (car history)) 3)
         (s14-intake-address-triples-p (cdr history)))))

(local (defthmd s14-intake-history-only-retains-three-fields
  (s14-intake-address-triples-p (s14-address-history reads))
  :hints (("Goal" :induct (s14-address-history reads)
           :in-theory (enable s14-address-history s14-intake-address-triples-p take)))))

(local (defthmd s14-intake-combines-only-address-triples
  (implies (and (s14-intake-address-triples-p a) (s14-intake-address-triples-p b))
           (s14-intake-address-triples-p (append a b)))
  :hints (("Goal" :induct (len a)
           :in-theory (enable binary-append s14-intake-address-triples-p)))))

(defthmd s14-intake-the-observer-prefix-retains-only-bank-lane-and-address
  (s14-intake-address-triples-p (s14-intake-history-addresses pc prior rx0 rx1))
  :hints (("Goal"
           :in-theory (union-theories '(s14-intake-history-addresses
                                       s14-intake-history-only-retains-three-fields
                                       s14-intake-combines-only-address-triples)
                                     (theory 'minimal-theory))
           :do-not-induct t)))

(defthmd s14-intake-v2-accepts-the-one-real-row-for-an-identical-argument
  (let* ((bank (s14-role-name role))
         (row (or (assoc-eq bank reads0) (assoc-eq bank reads1)))
         (event (list :read owner (car argument) (cadr argument))))
    (implies (and (not (eq bank :immediate))
                  (s14-intake-argument-p role argument reads0 reads1 prior rx0 rx1 rx2))
             (acl2::tp-v2-effects-okp
              (list event event) (s14-lane-events :read owner (list row)))))
  :hints (("Goal"
           :in-theory (union-theories '(s14-intake-argument-p s14-lane-events
                                       acl2::tp-v2-effects-okp acl2::tp-v2-read-batch-p
                                       acl2::tp-v2-match-reads member-equal
                                       car-cons cdr-cons (:e endp) (:e equal))
                                     (theory 'minimal-theory))
           :do-not-induct t)))
