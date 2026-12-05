; Follow the eight query and key rotary reads from their physical PROM through the signed model coefficient.
(in-package "SV")
(include-book "fitted-trained-tape-through-query-key-value-history" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(defconst *ts-rtr-sites* '(22 23 24 25 30 31 32 33))
(defun ts-rtr-sine-p (pc) (member-equal pc '(23 24 31 32)))
(defun ts-rtr-q (next) (s14-public-limit-term 16 (ts-add-reg '("core" "rotary_rom" . "bp_reg_sync") next)))
(defun ts-rtr-address (pc)
 (svex-call 'concat (list 2 (ts-gain-row) (svex-call 'concat (list 7 (ts-launch-observe :position) (if (ts-rtr-sine-p pc) 1 0))))))
(defun ts-rtr-select (pc) (svex-call 'partsel (list (svex-call 'concat (list 4 0 (ts-rtr-address pc))) 16 (svex-quote (car *s14-native-rotary*)))))
(defun ts-rtr-guard (pc age)
 (m5d-vg-all (list (ts-factor-cursor pc age) (ts-head-clock-sized 10 (ts-gain-row)) (ts-head-clock-sized 7 (ts-launch-observe :position)))))
(defun ts-rtr-port (pc age actual)
 (ts-qd-selected (ts-rtr-guard pc age) (if actual (ts-rtr-q t) (if (equal age 0) (ts-rtr-select pc) (ts-rtr-q nil)))))
(ts-factor-compare (ts-rtr-port 22 0 t) (ts-rtr-port 22 0 nil) ts-rtr-22-at-0)
(ts-factor-compare (ts-rtr-port 22 1 t) (ts-rtr-port 22 1 nil) ts-rtr-22-at-1)
(ts-factor-compare (ts-rtr-port 23 0 t) (ts-rtr-port 23 0 nil) ts-rtr-23-at-0)
(ts-factor-compare (ts-rtr-port 23 1 t) (ts-rtr-port 23 1 nil) ts-rtr-23-at-1)
(ts-factor-compare (ts-rtr-port 24 0 t) (ts-rtr-port 24 0 nil) ts-rtr-24-at-0)
(ts-factor-compare (ts-rtr-port 24 1 t) (ts-rtr-port 24 1 nil) ts-rtr-24-at-1)
(ts-factor-compare (ts-rtr-port 25 0 t) (ts-rtr-port 25 0 nil) ts-rtr-25-at-0)
(ts-factor-compare (ts-rtr-port 25 1 t) (ts-rtr-port 25 1 nil) ts-rtr-25-at-1)
(ts-factor-compare (ts-rtr-port 30 0 t) (ts-rtr-port 30 0 nil) ts-rtr-30-at-0)
(ts-factor-compare (ts-rtr-port 30 1 t) (ts-rtr-port 30 1 nil) ts-rtr-30-at-1)
(ts-factor-compare (ts-rtr-port 31 0 t) (ts-rtr-port 31 0 nil) ts-rtr-31-at-0)
(ts-factor-compare (ts-rtr-port 31 1 t) (ts-rtr-port 31 1 nil) ts-rtr-31-at-1)
(ts-factor-compare (ts-rtr-port 32 0 t) (ts-rtr-port 32 0 nil) ts-rtr-32-at-0)
(ts-factor-compare (ts-rtr-port 32 1 t) (ts-rtr-port 32 1 nil) ts-rtr-32-at-1)
(ts-factor-compare (ts-rtr-port 33 0 t) (ts-rtr-port 33 0 nil) ts-rtr-33-at-0)
(ts-factor-compare (ts-rtr-port 33 1 t) (ts-rtr-port 33 1 nil) ts-rtr-33-at-1)

(local
 (defthmd ts-rtr-original-image
   (equal (s14-fixed-rotary-words) (acl2::s14-flat-canonical-rotary))))

(local
 (defthmd ts-rtr-physical-lookup
   (equal (s14-prom-plane-lookup 16 index (list image))
          (loghead 16 (logtail (* 16 index) image)))
   :hints (("Goal" :in-theory (enable s14-prom-plane-lookup)))))

(local
 (defthmd ts-rtr-signed-read
   (let ((index (s14-flat-address address)))
     (implies (acl2::s14-model-index-p address acl2::*s14-rotary-dimensions*)
       (equal (logext 16 (loghead 16 (logtail (* 16 index) (car *s14-native-rotary*))))
              (acl2::tp-read address ram (acl2::stories260k-fixed-rom) tape))))
   :hints (("Goal"
     :use ((:instance s14-native-weight-and-rotary-flat-address-is-the-logical-index (addr address))
           (:instance s14-every-immutable-bank-word (ra (s14-flat-address address)))
           (:instance acl2::s14-trained-weights-rotary-and-exponential-flat-words-are-exactly-m1-tensor-reads
                      (acl2::addr address) (acl2::ram ram) (acl2::tape tape))
           (:instance ts-rtr-physical-lookup
                      (index (s14-flat-address address)) (image (car *s14-native-rotary*)))
           ts-rtr-original-image)
     :in-theory (union-theories '(s14-rotary-value (:e car) (:e cons)) (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd ts-rtr-packed-offset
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
 (defthmd ts-rtr-eval-image
   (implies (and (integerp image) (natp (svex-eval address env)))
     (equal (svex-eval (svex-call 'partsel
                        (list (svex-call 'concat (list 4 0 address)) 16 (svex-quote image))) env)
            (loghead 16 (logtail (* 16 (svex-eval address env)) image))))
   :hints (("Goal"
     :use ((:instance ts-rtr-packed-offset
              (index (svex-eval address env))))
     :in-theory (e/d (svex-eval svexlist-eval svex-apply svex-kind svex-quote->val)
                     (4vec-part-select 4vec-concat loghead logtail))
     :do-not-induct t))))
(defun ts-rtr-index (pc pos row) (logapp 2 row (logapp 7 pos (if (ts-rtr-sine-p pc) 1 0))))
(defun ts-rtr-model-address (pc pos row)
 (list :rom (if (ts-rtr-sine-p pc) :sin :cos) 0 pos (loghead 2 row)))
(local (fgl::def-fgl-thm ts-rtr-packed-bounded-address
 (let ((r (loghead 10 row)) (p (loghead 7 pos)))
   (and (acl2::s14-model-index-p (list :rom :cos 0 p (loghead 2 r)) acl2::*s14-rotary-dimensions*)
        (acl2::s14-model-index-p (list :rom :sin 0 p (loghead 2 r)) acl2::*s14-rotary-dimensions*)
        (natp (logapp 2 r (logapp 7 p 0)))
        (natp (logapp 2 r (logapp 7 p 1)))
        (equal (logapp 2 r (logapp 7 p 0)) (s14-flat-address (list :rom :cos 0 p (loghead 2 r))))
        (equal (logapp 2 r (logapp 7 p 1)) (s14-flat-address (list :rom :sin 0 p (loghead 2 r))))))
 :rule-classes nil))
(local (defthmd ts-rtr-model-dimensions
 (implies (and (unsigned-byte-p 7 pos) (unsigned-byte-p 10 row))
   (and (acl2::s14-model-index-p (ts-rtr-model-address pc pos row) acl2::*s14-rotary-dimensions*)
        (equal (ts-rtr-index pc pos row) (s14-flat-address (ts-rtr-model-address pc pos row)))
        (natp (ts-rtr-index pc pos row))))
 :hints (("Goal" :use (ts-rtr-packed-bounded-address) :in-theory (union-theories '(ts-rtr-model-address ts-rtr-index acl2::loghead-identity
        (:e natp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-rtr-observed-address
 (let ((pos (svex-eval (ts-launch-observe :position) env)) (row (svex-eval (ts-gain-row) env)))
 (implies (and (unsigned-byte-p 7 pos) (unsigned-byte-p 10 row))
    (equal (svex-eval (ts-rtr-address pc) env) (ts-rtr-index pc pos row))))
 :hints (("Goal" :in-theory (union-theories '(ts-rtr-index ts-rtr-address ts-rng-concat-on-integers acl2::unsigned-byte-p-forward
       ts-row-eval-of-integer (:t logapp) (:e natp) (:e integerp) (:e equal)) (theory 'minimal-theory))))))
(local (defthmd ts-rtr-rom-operand
 (let ((pos (svex-eval (ts-launch-observe :position) env)) (row (svex-eval (ts-gain-row) env)))
 (implies (and (unsigned-byte-p 7 pos) (unsigned-byte-p 10 row))
    (equal (logext 16 (svex-eval (ts-rtr-select pc) env)) (acl2::tp-read (ts-rtr-model-address pc pos row) ram (acl2::stories260k-fixed-rom) tape))))
 :hints (("Goal" :use ((:instance ts-rtr-model-dimensions (pos (svex-eval (ts-launch-observe :position) env)) (row (svex-eval (ts-gain-row) env)))
    (:instance ts-rtr-signed-read (address (ts-rtr-model-address pc (svex-eval (ts-launch-observe :position) env) (svex-eval (ts-gain-row) env))))
    (:instance ts-rtr-eval-image (address (ts-rtr-address pc)) (image (car *s14-native-rotary*))))
    :in-theory (union-theories '(ts-rtr-select ts-rtr-observed-address (:e car) (:e integerp) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-rtr-known-equality
 (equal (svex-eval (m5d-vg-test '=== a b) env) (if (equal (svex-eval a env) (svex-eval b env)) 1 0))
 :hints (("Goal" :in-theory (enable m5d-vg-test s14-public-limit-term svex-eval svexlist-eval svex-apply 4vec-=== 4vec-equiv 4vec-concat bool->vec)))))
(local (defthmd ts-rtr-eval-bitand
 (equal (svex-eval (svex-call 'bitand (list a b)) env) (4vec-bitand (svex-eval a env) (svex-eval b env)))
 :hints (("Goal" :in-theory (e/d (svex-eval svexlist-eval svex-apply) (4vec-bitand))))))
(local (defthmd ts-rtr-cursor-value
 (implies (and (natp pc) (natp age) (ts-factor-clock-p pc age env)) (equal (svex-eval (ts-factor-cursor pc age) env) 1))
 :hints (("Goal" :in-theory (union-theories '(ts-factor-cursor ts-factor-clock-p ts-rtr-known-equality m5d-vg-all ts-rtr-eval-bitand
     ts-row-eval-of-integer natp (:e integerp) (:e 4vec-bitand) endp car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e endp) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))


(defun ts-rtr-clock-p (pc age env)
 (and (member-equal pc *ts-rtr-sites*) (member-equal age '(0 1)) (ts-factor-clock-p pc age env)
      (unsigned-byte-p 10 (svex-eval (ts-gain-row) env)) (unsigned-byte-p 7 (svex-eval (ts-launch-observe :position) env))))
(local (defthmd ts-rtr-guard-on
 (implies (ts-rtr-clock-p pc age env) (equal (svex-eval (ts-rtr-guard pc age) env) 1))
 :hints (("Goal" :in-theory (union-theories '(ts-rtr-clock-p ts-rtr-guard ts-rtr-cursor-value m5d-vg-all ts-rtr-eval-bitand
       ts-product-clock-defined-size-makes-the-test-true ts-row-eval-of-integer member-equal car-cons cdr-cons endp
       (:e car) (:e cdr) (:e consp) (:e endp) (:e natp) (:e integerp) (:e 4vec-bitand) (:e equal))
       (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-rtr-cones
 (implies (and (member-equal pc *ts-rtr-sites*) (member-equal age '(0 1)))
    (equal (svex-eval (ts-rtr-port pc age t) env) (svex-eval (ts-rtr-port pc age nil) env)))
 :hints (("Goal" :use (ts-rtr-22-at-0 ts-rtr-22-at-1 ts-rtr-23-at-0 ts-rtr-23-at-1 ts-rtr-24-at-0 ts-rtr-24-at-1 ts-rtr-25-at-0 ts-rtr-25-at-1 ts-rtr-30-at-0 ts-rtr-30-at-1 ts-rtr-31-at-0 ts-rtr-31-at-1 ts-rtr-32-at-0 ts-rtr-32-at-1 ts-rtr-33-at-0 ts-rtr-33-at-1)
    :in-theory (union-theories '(member-equal car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e equal))
         (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-rtr-actual-next
 (implies (ts-rtr-clock-p pc age env)
   (equal (svex-eval (ts-rtr-q t) env)
      (if (equal age 0) (svex-eval (ts-rtr-select pc) env) (svex-eval (ts-rtr-q nil) env))))
 :hints (("Goal" :use (ts-rtr-cones ts-rtr-guard-on
      (:instance ts-probability-true-guard-selects-the-expression (en (ts-rtr-guard pc age)) (rhs (ts-rtr-q t)))
      (:instance ts-probability-true-guard-selects-the-expression (en (ts-rtr-guard pc age)) (rhs (if (equal age 0) (ts-rtr-select pc) (ts-rtr-q nil)))))
    :in-theory (union-theories '(ts-rtr-port ts-rtr-clock-p ts-qd-selected (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-rtr-follow
 (implies (ts-qn-bits-p p) (equal (svex-eval (ts-rtr-q nil) (ts-qn-env q (ts-row-state-after prior p)))
                                   (svex-eval (ts-rtr-q t) (ts-qn-env p prior))))
 :hints (("Goal" :use ((:instance ts-rad-a-physical-state-word-follows-one-clock (width 16) (path '("core" "rotary_rom" . "bp_reg_sync"))))
    :in-theory (union-theories '(ts-rtr-q ts-launch-word ts-add-reg ts-factor-rising-env (:e ts-head-weight-path-compatible-p) (:e natp) (:e equal))
        (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-rtr-the-eight-rotary-instructions-fetch-the-original-signed-sine-or-cosine-and-hold-it-for-multiplication
 (let* ((env (ts-qn-env p prior)) (next (ts-qn-env q (ts-row-state-after prior p)))
        (pos (svex-eval (ts-launch-observe :position) env)) (row (svex-eval (ts-gain-row) env)))
 (implies (and (ts-qn-bits-p p) (ts-rtr-clock-p pc age env))
    (if (equal age 0)
       (equal (logext 16 (svex-eval (ts-rtr-q nil) next)) (acl2::tp-read (ts-rtr-model-address pc pos row) ram (acl2::stories260k-fixed-rom) tape))
       (equal (svex-eval (ts-rtr-q nil) next) (svex-eval (ts-rtr-q nil) env)))))
 :hints (("Goal" :use (ts-rtr-follow (:instance ts-rtr-actual-next (env (ts-qn-env p prior)))
       (:instance ts-rtr-rom-operand (env (ts-qn-env p prior))))
    :in-theory (union-theories '(ts-rtr-clock-p (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
