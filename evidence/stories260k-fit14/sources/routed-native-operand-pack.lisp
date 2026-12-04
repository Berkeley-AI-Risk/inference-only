(in-package "SV")
(include-book "routed-simple-m1" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "ordinary-entry-fetch" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "issue-port-transfer" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defun s14-delivery-pack-bits (fields values)
 (if (endp fields) 0
    (logapp (cadar fields) (cdr (assoc-equal (caar fields) values)) (s14-delivery-pack-bits (cdr fields) values))))
(defund s14-delivery-packed-field-layout () acl2::*s14-fast-native-source-fields*)
(defun s14-delivery-pack (values) (s14-delivery-pack-bits (s14-delivery-packed-field-layout) values))
(local (defthm s14-written-low-high-bitfield-integer
 (integerp (s14-delivery-pack-bits fields values)) :rule-classes :type-prescription))

; Each fitted field has its own signedness interpretation. Generate the bit-position
; lemmas directly from the pinned low-to-high field table before packing bank words.
(defun s14-delivery-field-name (name)
 (acl2::packn-pos (list 's14-delivery-offset- (str::upcase-string name)) 's14-delivery-pack))
(defun s14-delivery-offset-lemmas (fields)
 (if (endp fields) nil
   (let* ((row (car fields)) (name (car row)) (width (cadr row)))
     (cons `(local (defthm ,(s14-delivery-field-name name)
       (equal (s14-fast-source-word ,name (s14-delivery-pack values))
              (loghead ,width (cdr (assoc-equal ,name values))))
       :hints (("Goal" :in-theory
          (e/d (s14-fast-source-word s14-delivery-pack s14-delivery-packed-field-layout
                s14-delivery-pack-bits bitops::loghead-of-logapp-1 bitops::logtail-of-logapp-2)
               (loghead logtail logapp assoc-equal))))))
          (s14-delivery-offset-lemmas (cdr fields))))))
(make-event (cons 'progn (s14-delivery-offset-lemmas acl2::*s14-fast-native-source-fields*)))
(defthmd s14-native-fast-word-at-every-recorded-field-position
 (let ((entry (assoc-equal name (s14-delivery-packed-field-layout))))
  (implies entry (equal (s14-fast-source-word name (s14-delivery-pack values))
                       (loghead (nth 1 entry) (cdr (assoc-equal name values))))))
 :hints (("Goal" :cases ((equal name "a") (equal name "att") (equal name "b") (equal name "best") (equal name "c") (equal name "den") (equal name "e") (equal name "endpoint") (equal name "gate") (equal name "i") (equal name "k") (equal name "kc-selected") (equal name "kc0") (equal name "kc1") (equal name "logit") (equal name "low") (equal name "max") (equal name "n") (equal name "out") (equal name "prob") (equal name "q") (equal name "rotary") (equal name "score") (equal name "ss") (equal name "sum") (equal name "tape") (equal name "token") (equal name "up") (equal name "v") (equal name "vc-selected") (equal name "vc0") (equal name "vc1") (equal name "weights") (equal name "winner") (equal name "x"))
 :in-theory (union-theories '(s14-delivery-packed-field-layout assoc-equal car-cons cdr-cons (:e nth)
       (:e equal) (:e car) (:e cdr) (:e consp) s14-delivery-offset-a s14-delivery-offset-att s14-delivery-offset-b s14-delivery-offset-best s14-delivery-offset-c s14-delivery-offset-den s14-delivery-offset-e s14-delivery-offset-endpoint s14-delivery-offset-gate s14-delivery-offset-i s14-delivery-offset-k s14-delivery-offset-kc-selected s14-delivery-offset-kc0 s14-delivery-offset-kc1 s14-delivery-offset-logit s14-delivery-offset-low s14-delivery-offset-max s14-delivery-offset-n s14-delivery-offset-out s14-delivery-offset-prob s14-delivery-offset-q s14-delivery-offset-rotary s14-delivery-offset-score s14-delivery-offset-ss s14-delivery-offset-sum s14-delivery-offset-tape s14-delivery-offset-token s14-delivery-offset-up s14-delivery-offset-v s14-delivery-offset-vc-selected s14-delivery-offset-vc0 s14-delivery-offset-vc1 s14-delivery-offset-weights s14-delivery-offset-winner s14-delivery-offset-x) (theory 'minimal-theory)) :do-not-induct t)))

; The static operand roles checked here are read from the 104 frozen instructions.
(defun s14-delivery-role (arg)
 (if (consp arg) (s14-read-bank arg) (list :immediate (s14-operand-expression arg))))
(defun s14-delivery-roles (args)
 (if (endp args) nil (cons (s14-delivery-role (car args)) (s14-delivery-roles (cdr args)))))
(defun s14-delivery-program-roles (ins)
 (append (s14-delivery-roles (cddr ins)) (case (car ins) (:embed '(:weights)) (:lut '(:exp)) (otherwise nil))))
(defun s14-delivery-plain-inputs-p (args)
 (if (endp args) t
  (let ((arg (car args)))
   (and (cond ((integerp arg) (signed-byte-p 64 arg))
              ((eq arg 'acl2::i) t)
              ((equal arg '(:tape acl2::pos)) t)
              (t (and (consp arg) (not (eq (car arg) :rom)) (member-eq (s14-read-bank arg) *s14-effect-banks*))))
        (s14-delivery-plain-inputs-p (cdr args))))))
(defun s14-delivery-site-description (pc)
 (let* ((ins (nth pc *s14-pc-insns*)) (row (nth pc *s14-native-observer-roles*)))
  (implies (s14-simple-pc-p pc)
    (and (equal (car ins) (car row))
         (equal (cadr row) (s14-delivery-program-roles ins))
         (s14-delivery-plain-inputs-p (cddr ins))
         (implies (eq (car ins) :embed) (and (eql pc 1) (equal (cddr ins) '((:token) acl2::i))))
         (implies (eq (car ins) :lut) (and (member-equal pc '(48 76)) (equal (cddr ins) '((:a)))))
         (implies (member-equal '(:tape acl2::pos) (cddr ins)) (equal pc 0))))))
(defun s14-delivery-checked-site-prefix (n)
 (if (zp n) t (and (s14-delivery-site-description (1- n)) (s14-delivery-checked-site-prefix (1- n)))))
(local (defthm s14-delivery-all-site-templates-pass (s14-delivery-checked-site-prefix 104)))
(local (defthm s14-delivery-checked-site-member
 (implies (and (natp pc) (natp n) (< pc n) (s14-delivery-checked-site-prefix n))
          (s14-delivery-site-description pc))
 :hints (("Goal" :induct (s14-delivery-checked-site-prefix n)
          :in-theory (e/d (s14-delivery-checked-site-prefix) (s14-delivery-site-description)))
         ("Subgoal *1/2" :cases ((equal pc (1- n)))))))
(defthmd s14-delivery-all-fast-sites-have-the-actual-ordered-operand-roles
 (implies (and (natp pc) (< pc 104)) (s14-delivery-site-description pc))
 :hints (("Goal" :use (s14-delivery-all-site-templates-pass (:instance s14-delivery-checked-site-member (n 104)))
           :in-theory (union-theories '((:e natp)) (theory 'minimal-theory)))))
(defun s14-delivery-original-ordinary-words (mapping pc indices storage)
 (if (endp mapping) nil
    (let* ((p (car mapping)) (bank (car p)) (rest (s14-delivery-original-ordinary-words (cdr mapping) pc indices storage)))
     (if (member-eq bank *s14-effect-banks*)
       (acons (cadr p) (s14-actual-ordinary-source-edges bank pc indices (cdr (assoc-eq bank storage))) rest)
       rest))))
(defun s14-delivery-field-value (name vs) (cdr (assoc-equal name vs)))
(defun s14-delivery-ordinary-layout-works (banks)
 (if (endp banks) t
  (let* ((bank (car banks)) (name (cadr (assoc-eq bank *s14-fast-source-map*))) (field (assoc-equal name (s14-delivery-packed-field-layout))))
   (and (stringp name) field (equal (nth 1 field) (s14-ordinary-source-width bank))
        (s14-delivery-ordinary-layout-works (cdr banks))))))
(local (defthm s14-delivery-widths-are-the-original-storage-widths (s14-delivery-ordinary-layout-works *s14-effect-banks*)))
(defun s14-delivery-base-words (pc indices storage specials)
 (append (s14-delivery-original-ordinary-words *s14-fast-source-map* pc indices storage) specials))

; Associate every selected operand with its actual fitted field.
(defun s14-delivery-native-source-payload (pc idx storage i tape w es unused)
 (s14-delivery-pack (s14-delivery-base-words pc idx storage
    (list* (cons "i" i) (cons "tape" tape) (cons "weights" w) (cons "low" (car es)) (cons "endpoint" (cadr es)) unused))))
(defthmd s14-delivery-physical-source-slices-for-special-and-register-operands
 (let ((payload (s14-delivery-native-source-payload pc idx storage i tape w es unused)))
  (and (equal (s14-fast-source-word "i" payload) (loghead 9 i))
       (equal (s14-fast-role-value :tape payload) (loghead 9 tape))
       (equal (s14-fast-role-value :weights payload) (logext 10 w))
       (equal (s14-fast-source-word "endpoint" payload) (loghead 1 (cadr es)))
       (equal (s14-fast-source-word "low" payload) (loghead 31 (car es)))
       (equal (s14-fast-role-value :exp payload) (if (equal (loghead 1 (cadr es)) 1) 121 (loghead 31 (car es))))))
 :hints (("Goal" :in-theory
  (e/d (s14-delivery-native-source-payload s14-delivery-base-words s14-delivery-original-ordinary-words
            s14-native-fast-word-at-every-recorded-field-position s14-delivery-packed-field-layout
            s14-fast-role-value s14-role-name)
       (s14-delivery-pack s14-actual-ordinary-source-edges s14-fast-source-word loghead logext))
  :do-not-induct t)))
(defund s14-delivery-ordinary-bank-set () *s14-effect-banks*)
(defthmd s14-delivery-each-real-ordinary-payload-field-is-the-two-native-storage-edges
 (let ((src (s14-delivery-native-source-payload pc idx storage i tape w es unused)))
  (implies (member-eq bank (s14-delivery-ordinary-bank-set))
      (equal (s14-fast-role-value bank src)
           (logext (s14-ordinary-source-width bank)
             (s14-actual-ordinary-source-edges bank pc idx (cdr (assoc-eq bank storage)))))))
 :hints (("Goal" :cases ((equal bank :token) (equal bank :ss) (equal bank :den) (equal bank :a) (equal bank :b) (equal bank :c) (equal bank :e) (equal bank :best) (equal bank :winner) (equal bank :x) (equal bank :n) (equal bank :q) (equal bank :k) (equal bank :v) (equal bank :out) (equal bank :score) (equal bank :prob) (equal bank :max) (equal bank :sum) (equal bank :att) (equal bank :gate) (equal bank :up) (equal bank :logit))
   :in-theory (e/d (s14-delivery-native-source-payload s14-delivery-base-words s14-delivery-original-ordinary-words
          s14-delivery-ordinary-bank-set s14-native-fast-word-at-every-recorded-field-position
          s14-delivery-packed-field-layout s14-fast-role-value s14-role-name s14-ordinary-source-width)
        (s14-delivery-pack s14-actual-ordinary-source-edges s14-fast-source-word loghead logext))
   :do-not-induct t)))
(defun s14-delivery-original-read-matches (arg pc idx locals storage ram rom tape)
 (let ((bank (s14-read-bank arg)))
  (if (member-eq bank *s14-effect-banks*)
   (let ((addr (acl2::tp-address arg locals)))
    (s14-matching-ordinary-entry bank pc idx (s14-flat-address addr) (acl2::tp-read addr ram rom tape) (cdr (assoc-eq bank storage))))
   t)))
(defun s14-delivery-original-reads-match (args pc idx locals storage ram rom tape)
 (if (endp args) t (and (s14-delivery-original-read-matches (car args) pc idx locals storage ram rom tape)
                        (s14-delivery-original-reads-match (cdr args) pc idx locals storage ram rom tape))))
(defthmd s14-delivery-literal-or-counter-role
 (let* ((src (s14-delivery-native-source-payload pc idx storage i data w es unused))
        (locals (s14-entry-locals i j k ell pos)))
  (implies (and (unsigned-byte-p 9 i) (or (signed-byte-p 64 arg) (equal arg 'acl2::i)))
   (equal (s14-fast-role-value (s14-delivery-role arg) src) (acl2::tp-index arg locals))))
 :hints (("Goal" :cases ((equal arg 'acl2::i))
    :use ((:instance s14-matched-source-wire-delivers-the-untruncated-logical-word
             (pins (list (cons "ii" i))) (locals (s14-entry-locals i j k ell pos))))
    :in-theory (e/d (s14-delivery-role s14-role-name s14-fast-role-value s14-delivery-physical-source-slices-for-special-and-register-operands
          s14-port-carries-source-p s14-source-value s14-entry-locals acl2::tp-index acl2::tp-get svex-env-lookup 4vec-fix acl2::loghead-identity)
       (s14-fast-source-word s14-delivery-native-source-payload s14-operand-expression svex-eval loghead logext))
    :do-not-induct t)))
(defthmd s14-delivery-ordinary-argument-from-its-original-cell
 (let* ((idx (s14-entry-indices i j k ell pos)) (locals (s14-entry-locals i j k ell pos))
        (src (s14-delivery-native-source-payload pc idx storage i data w es unused)))
  (implies (and (unsigned-byte-p 8 pc) (< pc 104) (s14-in-address-domain pc i j k ell pos token arg0)
           (consp arg) (not (eq (car arg) :rom)) (member-eq (s14-read-bank arg) (s14-delivery-ordinary-bank-set))
           (member-equal arg (cddr (nth pc *s14-pc-insns*))) (s14-delivery-original-read-matches arg pc idx locals storage ram rom tape))
    (equal (s14-fast-role-value (s14-delivery-role arg) src) (s14-source-value arg locals ram rom tape))))
 :hints (("Goal" :use ((:instance s14-native-ordinary-fetch-to-issue-clock-equals-m1-from-the-entering-storage-cell
                   (storage (cdr (assoc-eq (s14-read-bank arg) storage))))
          (:instance s14-delivery-each-real-ordinary-payload-field-is-the-two-native-storage-edges
                   (idx (s14-entry-indices i j k ell pos)) (bank (s14-read-bank arg)) (tape data)))
   :in-theory (union-theories (theory 'minimal-theory) '(s14-delivery-role s14-delivery-original-read-matches
           s14-source-value s14-delivery-ordinary-bank-set (:e member-equal) (:e equal) (:e cdr) (:e car)
           acl2::member-when-atom acl2::member-of-cons)) :do-not-induct t)))
