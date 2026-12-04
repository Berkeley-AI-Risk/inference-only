(in-package "SV")

(include-book "reset-contact-bridge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-public-preedge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-public-wire" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))
(local (include-book "centaur/bitops/equal-by-logbitp" :dir :system))
(local (include-book "centaur/sv/svex/rsh-concat" :dir :system))
(local (include-book "ihs/quotient-remainder-lemmas" :dir :system))
(local (acl2::set-slow-alist-action nil))

(defun s14-fetch-pin-vector (wires snapshot)
  (if (endp wires) 0
    (4vec-concat 1 (svex-env-lookup (car wires) snapshot)
                 (s14-fetch-pin-vector (cdr wires) snapshot))))

(local
 (defthm s14-fetch-pin-vector-is-four-valued
   (4vec-p (s14-fetch-pin-vector wires snapshot))
   :hints (("Goal" :in-theory (enable s14-fetch-pin-vector)))))

(defun s14-fetch-one-bit-pins (wires snapshot)
  (if (endp wires) t
    (let ((raw (svex-env-lookup (car wires) snapshot)))
      (and (stringp (car wires))
           (equal (4vec-concat 1 raw 0) raw)
           (s14-fetch-one-bit-pins (cdr wires) snapshot)))))

(local
 (defthmd s14-fetch-known-vector-keeps-its-bit-and-tail
   (let ((word (4vec-concat 1 bit rest)))
     (implies (and (4vec-p bit) (4vec-p rest) (natp word)
                   (equal (4vec-concat 1 bit 0) bit))
       (and (bitp bit) (natp rest) (equal word (+ bit (* 2 rest))))))
   :hints (("Goal"
     :use ((:instance 4vec-concat-associative (w1 1) (w2 1) (a bit) (b rest) (c 0))
           (:instance 4vec-rsh-of-concat (sh 1) (w 1) (x bit) (y rest))
           (:instance acl2::integerp-mod (m bit) (n 2)))
     :in-theory (e/d (4vec-concat 4vec-rsh 4vec-shift-core 4vec->upper 4vec->lower
                 4vec 2vec 2vec-p 2vec->val bitp logapp loghead logtail)
                (4vec-concat-associative 4vec-rsh-of-concat))
     :do-not-induct t))))

(defthmd s14-fetch-probe-reports-the-known-physical-vector
  (implies (and (svex-env-p snapshot) (s14-fetch-one-bit-pins wires snapshot)
                (natp (s14-fetch-pin-vector wires snapshot)))
    (equal (s14-probe-word wires snapshot) (s14-fetch-pin-vector wires snapshot)))
  :hints (("Goal" :induct (s14-fetch-pin-vector wires snapshot)
    :in-theory (e/d (s14-probe-word s14-fetch-pin-vector s14-fetch-one-bit-pins)
                   (s14-probe-bit 4vec-concat svex-env-lookup)))
    ("Subgoal *1/2"
     :use ((:instance s14-fetch-known-vector-keeps-its-bit-and-tail
              (bit (svex-env-lookup (car wires) snapshot))
              (rest (s14-fetch-pin-vector (cdr wires) snapshot)))
           (:instance s14-reset-contact-is-real-probe-when-known
              (wire (car wires))))
     :in-theory (e/d (s14-probe-word s14-fetch-pin-vector s14-fetch-one-bit-pins
                      s14-reset-contact 4vec-p-of-svex-env-lookup
                      s14-fetch-pin-vector-is-four-valued)
                     (s14-probe-bit 4vec-concat svex-env-lookup)))))

(local
 (defthmd s14-fetch-concat-first-bit
   (implies (natp n)
     (equal (4vec-concat (1+ n) (4vec-concat 1 bit tail) high)
            (4vec-concat 1 bit (4vec-concat n tail high))))
   :hints (("Goal"
     :use ((:instance 4vec-concat-associative
              (w1 (1+ n)) (w2 1) (a bit) (b tail) (c high)))
     :in-theory (e/d (2vec-p 2vec->val 2vec natp 4vec 4vec->upper 4vec->lower)
                     (4vec-concat-associative 4vec-concat))
     :do-not-induct t))))

(defthmd s14-fetch-vector-appends-the-next-physical-bit
  (equal (s14-fetch-pin-vector (append wires (list wire)) snapshot)
         (4vec-concat (len wires) (s14-fetch-pin-vector wires snapshot)
                      (4vec-concat 1 (svex-env-lookup wire snapshot) 0)))
  :hints (("Goal" :induct (len wires)
    :in-theory (e/d (s14-fetch-pin-vector len 4vec-concat-of-0
                     s14-fetch-concat-first-bit)
                    (4vec-concat svex-env-lookup 4vec-concat-associative)))))

(defthmd s14-fetch-one-bit-pin-widths-compose
  (equal (s14-fetch-one-bit-pins (append a b) snapshot)
         (and (s14-fetch-one-bit-pins a snapshot) (s14-fetch-one-bit-pins b snapshot)))
  :hints (("Goal" :induct (append a b)
    :in-theory (enable s14-fetch-one-bit-pins))))

(defthmd s14-fetch-low-cut-evaluates
  (implies (natp width)
    (equal (svex-eval (s14-public-limit-term width term) env)
           (4vec-concat width (svex-eval term env) 0)))
  :hints (("Goal" :in-theory (enable s14-public-limit-term svex-eval svexlist-eval svex-apply
                           svex-kind svex-quote->val 4vec-p 4vec-fix))))

(defun s14-fetch-pin-slice (bit term)
  (s14-public-limit-term 1 (svex-call 'rsh (list (nfix bit) term))))

(defthmd s14-fetch-pin-slice-evaluates
  (implies (natp bit)
    (equal (svex-eval (s14-fetch-pin-slice bit term) env)
           (4vec-concat 1 (4vec-rsh bit (svex-eval term env)) 0)))
  :hints (("Goal" :in-theory (enable s14-fetch-pin-slice s14-fetch-low-cut-evaluates
                          svex-eval svexlist-eval svex-apply
                          svex-kind svex-quote->val 4vec-p 4vec-fix))))

(defthmd s14-fetch-slice-of-slice-is-one-bit
  (equal (4vec-concat 1 (4vec-concat 1 low 0) 0)
         (4vec-concat 1 low 0))
  :hints (("Goal"
    :use ((:instance 4vec-concat-associative
              (w1 1) (w2 1) (a low) (b 0) (c 0)))
    :in-theory (union-theories '((:e 2vec-p) (:e 2vec->val) (:e <))
                               (theory 'minimal-theory)))))

(local
 (defthm s14-fetch-integers-have-two-equal-rails
   (implies (integerp v)
     (and (equal (4vec->upper v) v) (equal (4vec->lower v) v)))
   :hints (("Goal" :in-theory (enable 4vec->upper 4vec->lower)))))

(local
 (defthmd s14-fetch-splice-keeps-both-rails
   (implies (natp n)
     (equal (4vec-concat n x (4vec-rsh n x))
            (4vec-fix x)))
   :hints (("Goal"
     :in-theory (e/d (4vec-concat 4vec-rsh 4vec-shift-core
                      4vec->upper-of-4vec 4vec->lower-of-4vec
                      bitops::logapp-of-logtail right-shift-to-logtail 4vec-fix
                      s14-fetch-integers-have-two-equal-rails 4vec->upper 4vec->lower 4vec-p)
                     (logapp logtail 4vec
                      (acl2::tau-system)))
     :do-not-induct t))))

(defthmd s14-fetch-cut-at-the-next-bit
  (implies (natp n)
    (equal (4vec-concat n (4vec-concat n x 0)
                       (4vec-concat 1 (4vec-rsh n x) 0))
           (4vec-concat (1+ n) x 0)))
  :hints (("Goal"
    :use (s14-fetch-splice-keeps-both-rails
          (:instance 4vec-concat-associative
            (w1 n) (w2 n) (a x) (b 0) (c (4vec-concat 1 (4vec-rsh n x) 0)))
          (:instance 4vec-concat-associative
            (w1 (1+ n)) (w2 n) (a x) (b (4vec-rsh n x)) (c 0)))
    :in-theory (union-theories '(natp (:e 2vec-p) (:e 2vec->val) (:e <)
                      2vec-p 2vec->val 2vec 4vec-concat-of-4vec-fix-low
                      acl2::fold-consts-in-+ acl2::associativity-of-+ acl2::inverse-of-+
                      acl2::unicity-of-0 (:e 4vec) s14-fetch-integers-have-two-equal-rails)
                    (theory 'minimal-theory))
    :do-not-induct t)))

(defund s14-fetch-actual-post-form (wire)
  (s14-public-rising-form (svex-lookup wire (caddr (s14-machine-tables)))
                          (car (s14-machine-tables)) (cadddr (s14-machine-tables))))

(defthmd s14-fetch-post-snapshot-uses-the-compiled-edge
  (implies (and (bitp rx) (svex-lookup wire (caddr (s14-machine-tables))))
    (equal (svex-env-lookup wire (s14-public-native-post prior 1 rx))
           (svex-eval (s14-fetch-actual-post-form wire) (s14-public-native-base 1 rx prior))))
  :hints (("Goal"
    :use ((:instance s14-public-rising-form-meaning (rst 1)
             (rhs (svex-lookup wire (caddr (s14-machine-tables))))
             (seq (car (s14-machine-tables))) (params (cadddr (s14-machine-tables)))))
    :in-theory (union-theories '(s14-fetch-actual-post-form s14-public-native-base
                 s14-public-base-env s14-public-native-post s14-native-observed-rise
                 s14-native-half-clock svex-env-lookup-of-svex-alist-eval
                 s14-public-static-params-are-an-env car-cons cdr-cons
                 mv-nth (:e mv-nth) (:e zp) (:e bitp))
                (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-fetch-before-and-after-are-native-contact-environments
  (and (svex-env-p (s14-public-native-pre prior 1 rx))
       (svex-env-p (s14-public-native-post prior 1 rx)))
  :hints (("Goal"
    :use ((:instance s14-native-half-returns-environments (level 0) (rst 1) (postp nil))
          (:instance s14-native-half-returns-environments (level 1) (rst 1) (postp t)
              (prior (mv-nth 0 (s14-native-half-clock prior 0 1 rx nil)))))
    :in-theory (union-theories '(s14-public-native-pre s14-public-native-post
                 s14-native-observed-rise s14-half-clock-has-pair-shape mv-nth
                 (:e mv-nth) (:e zp) (:e binary-+) car-cons cdr-cons)
                (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
