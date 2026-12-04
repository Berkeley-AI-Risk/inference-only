; The cut book names individual physical pins. Elaborate their expressions in
; the same design and delayed-register space as the frozen native machine.
(in-package "SV")
(include-book "native-fast-register-clock" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-arithmetic-source-inputs" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(local (acl2::set-slow-alist-action nil))

(defun s14-arithmetic-probe-agrees-with-machine (probes pre)
  (if (endp probes) t
    (let ((old (hons-get (caar probes) pre)))
      (and (or (not old) (hons-equal (cdar probes) (cdr old)))
           (s14-arithmetic-probe-agrees-with-machine (cdr probes) pre)))))

(defun s14-arithmetic-elaborate-probes (state moddb aliases)
  (declare (xargs :mode :program :stobjs (state moddb aliases)))
  (b* (((mv (vl::vl-loadresult loaded) state)
        (vl::vl-load
         (vl::make-vl-loadconfig :start-files '("mapped.v" "native-primitives.sv")
              :search-path '(".") :include-dirs '(".")
              :defines (vl::vl-make-initial-defines '("SYNTHESIS")))))
       ((mv err board & bad)
        (vl::vl-design->sv-design "stories260k_board" loaded.design (vl::make-vl-simpconfig)))
       ((when (or err (vl::vl-design->mods bad))) (mv :design-error nil state moddb aliases))
       (service (change-design board :top "stories260k_service"))
       ((mv err comb seq constraints & & & moddb aliases)
        (svex-design-compile service :verbosep nil))
       ((unless (and (not err) (not constraints) (hons-equal seq (car (s14-machine-tables)))))
        (mv :different-fitted-delays nil state moddb aliases))
       (index (moddb-modname-get-index (design->top service) moddb))
       ((mv err contacts)
        (s14-named-port-probes acl2::*s14-native-arithmetic-probes* index moddb aliases))
       ((when err) (mv :bad-arithmetic-contact err state moddb aliases))
       (contacts (with-fast-alist comb (s14-composed-probes contacts comb)))
       ((unless (with-fast-alist (cadr (s14-machine-tables))
                    (s14-arithmetic-probe-agrees-with-machine contacts (cadr (s14-machine-tables)))))
        (mv :shared-probe-mismatch nil state moddb aliases))
       ((mv root table & backwards) (s14-pack-object contacts nil 0 nil))
       (- (fast-alist-free table))
       (entries (reverse backwards))
       ((unless (hons-equal contacts (s14-unpack-object entries nil 0 root)))
        (mv :arithmetic-probe-roundtrip nil state moddb aliases)))
    (mv nil (list entries root) state moddb aliases)))

(defun s14-arithmetic-compiled-probes (state)
  (declare (xargs :mode :program :stobjs state))
  (with-local-stobj moddb
    (mv-let (err value state moddb)
      (with-local-stobj aliases
        (mv-let (err value state moddb aliases)
          (s14-arithmetic-elaborate-probes state moddb aliases)
          (mv err value state moddb)))
      (mv err value state))))

(make-event
 (b* (((mv err packed state) (s14-arithmetic-compiled-probes state))
      ((when err) (er soft 's14-arithmetic-compiled-probes "~x0 ~x1" err packed)))
   (value `(defconst *s14-arithmetic-compiled-probes*
             (s14-unpack-object ',(car packed) nil 0 ',(cadr packed))))))

(defund s14-arithmetic-probes () *s14-arithmetic-compiled-probes*)

(defun s14-arithmetic-word-pins (names probes)
  (if (endp names) 0
    (svex-call 'concat
               (list 1 (or (svex-lookup (car names) probes) (svex-quote (4vec-x)))
                     (s14-arithmetic-word-pins (cdr names) probes)))))

(defun s14-arithmetic-source-normalize (term)
  (svex-rewrite-top (svex-compose term '(("core_clk" . 0)))))

(defund s14-arithmetic-source-word (field)
  (let ((names (cdr (assoc-equal field acl2::*s14-native-arithmetic-word-contacts*)))
        (probes (s14-arithmetic-probes)))
    (with-fast-alist probes
      (s14-arithmetic-source-normalize (s14-arithmetic-word-pins names probes)))))

(defthmd s14-arithmetic-eval-case-equal
  (equal (svex-eval (s14-arithmetic-case-equal a b) env)
         (if (equal (svex-eval a env) (svex-eval b env)) 1 0))
  :hints (("Goal" :in-theory (enable s14-arithmetic-case-equal
              s14-public-limit-term svex-eval svexlist-eval svex-apply
              4vec-=== 4vec-equiv 4vec-concat bool->vec))))

(local (defthmd s14-arithmetic-vector-is-binary-exactly-when-it-is-an-integer
  (implies (4vec-p val)
    (equal (2vec-p val) (integerp val)))
  :hints (("Goal" :in-theory (enable 4vec-p 4vec->upper 4vec->lower 2vec-p)))))

(defthmd s14-arithmetic-eval-known-word
  (equal (svex-eval (s14-arithmetic-known-word term) env)
         (if (integerp (svex-eval term env)) 1 0))
  :hints (("Goal" :in-theory (e/d (s14-arithmetic-known-word
              s14-arithmetic-eval-case-equal svex-eval svexlist-eval svex-apply
              4vec-< 2vec->val bool->vec
              s14-arithmetic-vector-is-binary-exactly-when-it-is-an-integer)
             (2vec-p)))))

(defthmd s14-arithmetic-eval-case-select
  (implies (bitp (svex-eval guard env))
    (equal (svex-eval (s14-arithmetic-select guard set unset) env)
           (if (equal (svex-eval guard env) 1)
               (svex-eval set env) (svex-eval unset env))))
  :hints (("Goal" :in-theory (enable bitp s14-arithmetic-select svex-eval
              svexlist-eval svex-apply 4vec-?* 3vec-?*))))

(defun s14-arithmetic-binary-word (width field)
  (let ((word (s14-arithmetic-source-word field)))
    (s14-public-limit-term width
      (s14-arithmetic-select (s14-arithmetic-known-word word) word 0))))

(local (defthmd s14-arithmetic-eval-sanitize-word
  (equal (svex-eval (s14-arithmetic-select (s14-arithmetic-known-word word) word 0) env)
         (ifix (svex-eval word env)))
  :hints (("Goal" :use ((:instance s14-arithmetic-eval-case-select
                     (guard (s14-arithmetic-known-word word)) (set word) (unset 0)))
    :in-theory (union-theories '(s14-arithmetic-eval-known-word ifix bitp
           (:e bitp) svex-eval-of-quoted (:e svex-kind) (:e svex-quote->val))
        (theory 'minimal-theory)) :do-not-induct t))))

(local (defthmd s14-arithmetic-limit-term-evaluation
  (implies (natp width)
    (equal (svex-eval (s14-public-limit-term width rhs) env)
           (4vec-concat width (svex-eval rhs env) 0)))
  :hints (("Goal" :in-theory (enable s14-public-limit-term svex-eval
                                     svexlist-eval svex-apply svex-kind svex-quote->val)))))

(local (defthmd s14-arithmetic-concat-normalized-word
  (implies (and (natp width) (integerp val))
    (equal (4vec-concat width val 0) (loghead width val)))
  :hints (("Goal" :in-theory (e/d (4vec-concat 4vec 4vec->upper 4vec->lower
                                     2vec-p 2vec->val bitops::logapp-of-j-0)
                                 (loghead))))))

(defthmd s14-arithmetic-eval-binary-word
  (implies (natp width)
    (equal (svex-eval (s14-arithmetic-binary-word width field) env)
           (loghead width (ifix (svex-eval (s14-arithmetic-source-word field) env)))))
  :hints (("Goal" :in-theory (union-theories '(s14-arithmetic-binary-word
              s14-arithmetic-eval-sanitize-word s14-arithmetic-limit-term-evaluation
              s14-arithmetic-concat-normalized-word (:type-prescription ifix))
             (theory 'minimal-theory)) :do-not-induct t)))

; Only the pointed-to bank needs data bits. Physical low EXP ROM is needed
; only on a nonendpoint lookup.
(defun s14-arithmetic-bank-ready (selector bank0 bank1)
  (let ((s (s14-arithmetic-source-word selector)))
    (s14-arithmetic-select (s14-arithmetic-case-equal s 1)
       (s14-arithmetic-known-word (s14-arithmetic-source-word bank1))
       (s14-arithmetic-select (s14-arithmetic-case-equal s 0)
         (s14-arithmetic-known-word (s14-arithmetic-source-word bank0)) 0))))
