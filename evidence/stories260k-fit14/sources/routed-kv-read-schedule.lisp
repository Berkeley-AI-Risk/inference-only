(in-package "SV")
(include-book "routed-kv-read-ports" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (defthmd m5d-rkv-prior-terms-agree
  (equal (svexlist-eval (m5d-vg-prior-terms rows) env) (s14-public-read-fields rows env))
 :hints (("Goal" :induct (m5d-vg-prior-terms rows)
   :in-theory (e/d (m5d-vg-prior-terms s14-public-read-fields svexlist-eval) (s14-public-previous-term))))))
(local (defthmd m5d-rkv-value-at-index
 (implies (and (natp i) (< i (len terms))) (equal (svex-eval (nth i terms) env) (nth i (svexlist-eval terms env))))
 :hints (("Goal" :induct (nth i terms) :in-theory (enable svexlist-eval nth)))))
(local (defthmd m5d-rkv-coord-read
 (implies (and (natp i) (< i 10))
  (equal (svex-eval (nth i (m5d-vg-prior-terms *m5d-vg-cursor-fields*)) env) (nth i (m5d-vg-cursor-view env))))
 :hints (("Goal" :use ((:instance m5d-rkv-value-at-index (terms (m5d-vg-prior-terms *m5d-vg-cursor-fields*)))
         (:instance m5d-rkv-prior-terms-agree (rows *m5d-vg-cursor-fields*)))
     :in-theory (union-theories '(m5d-vg-cursor-view (:e len) (:e m5d-vg-prior-terms)) (theory 'minimal-theory))))))
(local (defthmd m5d-rkv-coordinate-when-known
 (implies (and (equal (m5d-vg-cursor-view env) s) (natp n) (< n 10))
   (equal (svex-eval (nth n (m5d-vg-prior-terms *m5d-vg-cursor-fields*)) env) (nth n s)))
 :hints (("Goal" :use ((:instance m5d-rkv-coord-read (i n))) :in-theory (theory 'minimal-theory)))))
(local (defthmd m5d-rkv-concrete-equality
 (equal (svex-eval (m5d-vg-test '=== a b) env)
        (if (equal (svex-eval a env) (svex-eval b env)) 1 0))
 :hints (("Goal" :in-theory (enable m5d-vg-test s14-public-limit-term svex-eval svexlist-eval svex-apply
                            4vec-=== 4vec-equiv 4vec-concat bool->vec)))))
(local (defthmd m5d-rkv-concrete-less
 (implies (and (integerp (svex-eval a env)) (integerp (svex-eval b env)))
   (equal (svex-eval (m5d-vg-test '< a b) env) (if (< (svex-eval a env) (svex-eval b env)) 1 0)))
 :hints (("Goal" :in-theory (enable m5d-vg-test s14-public-limit-term svex-eval svexlist-eval svex-apply
                         4vec-< 2vec-p 2vec->val 4vec->upper 4vec->lower 4vec-concat bool->vec)))))
(local (defthmd m5d-rkv-logic-and
 (implies (and (bitp (svex-eval a env)) (bitp (svex-eval b env)))
  (equal (svex-eval (svex-call 'bitand (list a b)) env)
         (if (and (equal (svex-eval a env) 1) (equal (svex-eval b env) 1)) 1 0)))
 :hints (("Goal" :in-theory (enable svex-eval svexlist-eval svex-apply 4vec-bitand bitp)))))
(local (defthmd m5d-rkv-nth-cons-numeral
 (equal (nth n (cons a b)) (if (zp n) a (nth (1- n) b))) :hints (("Goal" :expand ((nth n (cons a b)))))))
(local (defthmd m5d-rkv-three-boolean-terms
 (implies (and (bitp (svex-eval a env)) (bitp (svex-eval b env)) (bitp (svex-eval c env)))
  (equal (svex-eval (m5d-vg-all (list a b c)) env)
         (if (and (equal (svex-eval a env) 1) (equal (svex-eval b env) 1) (equal (svex-eval c env) 1)) 1 0)))
 :hints (("Goal" :in-theory (union-theories '(m5d-vg-all m5d-rkv-logic-and bitp car-cons cdr-cons
               svex-eval-of-quoted (:e svex-kind) (:e svex-quote->val) (:e m5d-vg-all)) (theory 'minimal-theory))))))
(local (defthmd m5d-rkv-concat-variable-width
 (implies (natp w)
  (equal (svex-eval (svex-call 'concat (list w a b)) env)
         (4vec-concat w (svex-eval a env) (svex-eval b env))))
 :hints (("Goal" :in-theory (enable svex-eval svexlist-eval svex-apply svex-kind svex-quote->val)))))
(local (defthmd m5d-rkv-concat-integer
 (implies (and (natp w) (integerp a) (integerp b))
          (equal (4vec-concat w a b) (logapp w a b)))
 :hints (("Goal" :in-theory (enable 4vec-concat 4vec->upper 4vec->lower 2vec-p 2vec->val)))))
(local (defthmd m5d-rkv-two-boolean-terms
 (implies (and (bitp (svex-eval a env)) (bitp (svex-eval b env)))
  (equal (svex-eval (m5d-vg-all (list a b)) env)
         (if (and (equal (svex-eval a env) 1) (equal (svex-eval b env) 1)) 1 0)))
 :hints (("Goal" :in-theory (union-theories '(m5d-vg-all m5d-rkv-logic-and bitp car-cons cdr-cons
           svex-eval-of-quoted (:e svex-kind) (:e svex-quote->val) (:e m5d-vg-all)) (theory 'minimal-theory))))))
(defun m5d-rkv-read-active (v pc age) (and (equal pc (if v 51 43)) (equal age 0)))
(defun m5d-rkv-bank (ell) (if (< ell 4) 0 1))
(defun m5d-rkv-row (ell i j k)
 (logapp 3 k (logapp 2 (logtail 1 i) (logapp 7 j (loghead 2 ell)))))
(local (defthmd m5d-rkv-clock-in-coordinates
 (implies (equal (m5d-vg-cursor-view env) (list 1 0 pc age i j k ell pos limit))
  (equal (svex-eval (m5d-kv-read-clock v) env) (if (m5d-rkv-read-active v pc age) 1 0)))
 :hints (("Goal" :cases (v) :use ((:instance m5d-rkv-coordinate-when-known (n 2) (s (list 1 0 pc age i j k ell pos limit))) (:instance m5d-rkv-coordinate-when-known (n 3) (s (list 1 0 pc age i j k ell pos limit))))
 :in-theory (union-theories '(m5d-kv-read-clock m5d-rkv-read-active m5d-rkv-two-boolean-terms bitp
   m5d-rkv-concrete-equality m5d-rkv-nth-cons-numeral (:e natp) (:e bitp) (:e <) (:e zp) (:e binary-+) svex-eval-of-quoted (:e svex-kind) (:e svex-quote->val) (:e equal) car-cons cdr-cons) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd m5d-rkv-bank-in-coordinates
 (implies (and (equal (m5d-vg-cursor-view env) (list 1 0 pc age i j k ell pos limit)) (integerp ell) (bitp bank))
  (equal (svex-eval (m5d-kv-read-bank bank) env) (if (equal bank (m5d-rkv-bank ell)) 1 0)))
 :hints (("Goal" :cases ((equal bank 0)) :use ((:instance m5d-rkv-coordinate-when-known (n 7) (s (list 1 0 pc age i j k ell pos limit))))
 :in-theory (union-theories '(m5d-kv-read-bank m5d-rkv-bank bitp m5d-rkv-concrete-equality m5d-rkv-concrete-less (:e integerp)
   m5d-rkv-nth-cons-numeral (:e natp) (:e bitp) (:e <) (:e zp) (:e binary-+) svex-eval-of-quoted (:e svex-kind) (:e svex-quote->val) (:e equal) car-cons cdr-cons) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd m5d-rkv-rsh-integer
 (implies (integerp (svex-eval a env))
  (equal (svex-eval (svex-call 'rsh (list 1 a)) env) (logtail 1 (svex-eval a env))))
 :hints (("Goal" :in-theory (enable svex-eval svexlist-eval svex-apply 4vec-rsh 4vec-shift-core 2vec-p 2vec->val
                                    4vec->upper 4vec->lower logtail)))))
(local (defthmd m5d-rkv-row-in-coordinates
 (implies (and (equal (m5d-vg-cursor-view env) (list 1 0 pc age i j k ell pos limit))
               (integerp ell) (integerp i) (integerp j) (integerp k))
   (equal (svex-eval (m5d-kv-source-read-row) env) (m5d-rkv-row ell i j k)))
 :hints (("Goal" :use ((:instance m5d-rkv-coordinate-when-known (n 4) (s (list 1 0 pc age i j k ell pos limit))) (:instance m5d-rkv-coordinate-when-known (n 5) (s (list 1 0 pc age i j k ell pos limit))) (:instance m5d-rkv-coordinate-when-known (n 6) (s (list 1 0 pc age i j k ell pos limit))) (:instance m5d-rkv-coordinate-when-known (n 7) (s (list 1 0 pc age i j k ell pos limit))))
 :in-theory (union-theories '(m5d-kv-source-read-row m5d-rkv-row m5d-rkv-concat-integer m5d-rkv-rsh-integer
      s14-public-limit-term m5d-rkv-concat-variable-width (:t logapp) (:t logtail) (:t loghead) bitops::logapp-of-j-0
      (:e integerp) m5d-rkv-nth-cons-numeral (:e natp) (:e bitp) (:e <) (:e zp) (:e binary-+) svex-eval-of-quoted (:e svex-kind) (:e svex-quote->val) (:e equal) car-cons cdr-cons) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd m5d-rkv-domain-types
 (implies (s14-progress-domain (list 1 0 pc age i j k ell pos limit))
    (and (integerp i) (integerp j) (integerp k) (integerp ell)))
 :hints (("Goal" :in-theory (e/d (s14-progress-domain unsigned-byte-p) (s14-progress-decode)) :do-not-induct t))))

(defun m5d-rkv-reached (prior rx cursor)
 (and (equal (m5d-vg-cursor-view prior) cursor) (s14-progress-domain cursor)
      (m5d-vg-uncancelled prior rx) (m5d-vg-healthy-contacts prior rx)))
(defun m5d-rkv-read-typing (v bank prior rx)
 (let ((env (s14-public-native-base 1 rx prior)))
  (and (svex-env-boolmasks-ok env (m5d-rkv-check-mask nil 0 :run))
       (svex-env-boolmasks-ok env (m5d-rkv-check-mask v bank :enable))
       (svex-env-boolmasks-ok env (m5d-rkv-check-mask v 0 :location))
       (svex-env-boolmasks-ok env (m5d-rkv-check-mask v 0 :selector)))))
(local (defthmd m5d-rkv-operating-guard
 (implies (and (m5d-rkv-reached prior rx (list 1 0 pc age i j k ell pos limit)) (svex-env-boolmasks-ok (s14-public-native-base 1 rx prior) (m5d-rkv-check-mask nil 0 :run)))
   (equal (svex-eval (m5d-kv-test-guard) (s14-public-native-base 1 rx prior)) 1))
 :hints (("Goal" :use (m5d-vg-reached-inputs-enable-the-certified-native-edge (:instance m5d-all-physical-kv-read-and-issue-ports (env (s14-public-native-base 1 rx prior)) (bank 0) (v nil) (kind :run)))
 :in-theory (union-theories '(m5d-rkv-reached m5d-rkv-check-triple (:e m5d-rkv-checked-case) car-cons cdr-cons
       svex-eval-of-quoted (:e svex-kind) (:e svex-quote->val)) (theory 'minimal-theory)) :do-not-induct t))))
(defthmd m5d-real-kv-read-enabled-only-for-its-attention-instruction-and-depth
 (implies (and (booleanp v) (bitp bank) (m5d-rkv-reached prior rx (list 1 0 pc age i j k ell pos limit)) (m5d-rkv-read-typing v bank prior rx))
  (equal (m5d-kv-probe-bit (m5d-kv-read-pin v bank) prior rx)
         (if (and (m5d-rkv-read-active v pc age) (equal bank (m5d-rkv-bank ell))) 1 0)))
 :hints (("Goal" :use (m5d-rkv-operating-guard m5d-rkv-domain-types (:instance m5d-rkv-bank-in-coordinates (env (s14-public-native-base 1 rx prior)) ) (:instance m5d-rkv-clock-in-coordinates (env (s14-public-native-base 1 rx prior)) ) (:instance m5d-all-physical-kv-read-and-issue-ports (env (s14-public-native-base 1 rx prior)) (bank bank) (v v) (kind :enable))
       (:instance m5d-rkv-two-boolean-terms (env (s14-public-native-base 1 rx prior)) (a (m5d-kv-read-clock v)) (b (m5d-kv-read-bank bank))))
    :in-theory (union-theories '(m5d-rkv-check-triple m5d-kv-read-port-triple m5d-rkv-reached m5d-rkv-read-typing m5d-vg-view-reads-the-actual-prior-registers m5d-rkv-checked-case (:e member-equal) (:e equal) (:e bitp) (:e booleanp) car-cons cdr-cons m5d-kv-probe-bit) (theory 'minimal-theory)) :do-not-induct t)))
(defthmd m5d-real-kv-read-samples-its-scheduled-model-row
 (implies (and (booleanp v) (bitp bank) (m5d-rkv-reached prior rx (list 1 0 pc age i j k ell pos limit)) (m5d-rkv-read-typing v bank prior rx) (m5d-rkv-read-active v pc age))
  (equal (m5d-kv-sampled-read-address v prior rx) (m5d-rkv-row ell i j k)))
 :hints (("Goal" :use (m5d-rkv-operating-guard m5d-rkv-domain-types (:instance m5d-rkv-clock-in-coordinates (env (s14-public-native-base 1 rx prior)) )
         (:instance m5d-rkv-two-boolean-terms (env (s14-public-native-base 1 rx prior)) (a (m5d-kv-test-guard)) (b (m5d-kv-read-clock v)))
         (:instance m5d-rkv-row-in-coordinates (env (s14-public-native-base 1 rx prior)) ) (:instance m5d-all-physical-kv-read-and-issue-ports (env (s14-public-native-base 1 rx prior)) (bank 0) (v v) (kind :location)))
  :in-theory (union-theories '(m5d-rkv-check-triple m5d-kv-read-port-triple m5d-rkv-reached m5d-rkv-read-typing m5d-vg-view-reads-the-actual-prior-registers m5d-rkv-checked-case (:e member-equal) (:e equal) (:e bitp) (:e booleanp) car-cons cdr-cons m5d-kv-sampled-read-address) (theory 'minimal-theory)) :do-not-induct t)))
(defun m5d-rkv-selector (v physical)
 (4vec-concat 1 (svex-env-lookup (s14-public-register-key (m5d-kv-selector-name v)) physical) 0))
(local (defthmd m5d-rkv-one-bit-lookup
 (equal (svex-eval (s14-public-limit-term 1 (svex-var (s14-public-register-key name))) (s14-public-native-base 1 rx prior))
        (4vec-concat 1 (svex-env-lookup (s14-public-register-key name) prior) 0))
 :hints (("Goal" :in-theory (e/d (s14-public-limit-term svex-eval svexlist-eval svex-apply
                      m5d-kv-raw-previous-state-is-the-actual-delayed-register)
              (s14-public-native-base s14-machine-tables s14-public-register-key svex-env-lookup 4vec-concat))))))
(local (defthmd m5d-rkv-real-next-selector
 (implies (bitp rx)
  (equal (svex-eval (m5d-kv-selector-actual v) (s14-public-native-base 1 rx prior)) (m5d-rkv-selector v (s14-public-native-high prior 1 rx))))
 :hints (("Goal" :use ((:instance s14-public-fitted-register-on-the-real-rising-edge (rst 1) (name (m5d-kv-selector-name v))))
  :in-theory (union-theories '(m5d-kv-selector-actual svex-rewrite-top-correct m5d-rkv-selector
       m5d-rkv-concat-variable-width s14-public-limit-term m5d-kv-specialization-respects-the-actual-native-parameter-environment
       svex-eval-of-quoted (:e svex-kind) (:e svex-quote->val) (:e bitp) (:e natp))
       (theory 'minimal-theory)) :do-not-induct t))))
(local (defthmd m5d-rkv-if-bit
 (implies (bitp (svex-eval g env))
  (equal (svex-eval (svex-call '? (list g a b)) env) (if (equal (svex-eval g env) 1) (svex-eval a env) (svex-eval b env))))
 :hints (("Goal" :in-theory (enable svex-eval svexlist-eval svex-apply bitp 4vec-? 3vec-?)))))
(defthmd m5d-real-kv-selector-captures-the-fetch-depth-and-holds-otherwise
 (implies (and (booleanp v) (bitp rx) (bitp bank) (m5d-rkv-reached prior rx (list 1 0 pc age i j k ell pos limit)) (m5d-rkv-read-typing v bank prior rx))
    (equal (m5d-rkv-selector v (s14-public-native-high prior 1 rx))
           (if (m5d-rkv-read-active v pc age) (m5d-rkv-bank ell) (m5d-rkv-selector v prior))))
 :hints (("Goal" :use (m5d-rkv-operating-guard m5d-rkv-domain-types (:instance m5d-rkv-clock-in-coordinates (env (s14-public-native-base 1 rx prior)) )
            (:instance m5d-rkv-bank-in-coordinates (env (s14-public-native-base 1 rx prior)) (bank 1)) (:instance m5d-all-physical-kv-read-and-issue-ports (env (s14-public-native-base 1 rx prior)) (bank 0) (v v) (kind :selector))
            (:instance m5d-rkv-if-bit (env (s14-public-native-base 1 rx prior)) (g (m5d-kv-read-clock v)) (a (m5d-kv-read-bank 1))
              (b (s14-public-previous-term (list nil (m5d-kv-selector-name v) 1)))))
     :in-theory (union-theories '(m5d-rkv-check-triple m5d-kv-read-port-triple m5d-rkv-reached m5d-rkv-read-typing m5d-vg-view-reads-the-actual-prior-registers m5d-rkv-checked-case (:e member-equal) (:e equal) (:e bitp) (:e booleanp) car-cons cdr-cons m5d-rkv-bank m5d-rkv-real-next-selector s14-public-previous-term
         m5d-rkv-one-bit-lookup m5d-rkv-selector (:e svex-kind) (:e svex-quote->val))
      (theory 'minimal-theory)) :do-not-induct t)))

(defun m5d-rkv-ram-bit (v bank plane row prior)
 (4vec-concat 1 (4vec-part-select row 1 (4vec-concat 16384 (m5d-kv-raw-register v bank plane prior) (4vec-x))) 0))
(local (defthm m5d-rkv-response-when-enabled
 (and (equal (m5d-kv-read-response 1 row oldmem oldq)
             (4vec-concat 1 (4vec-part-select row 1 (4vec-concat 16384 oldmem (4vec-x))) 0))
      (equal (m5d-kv-read-response 0 row oldmem oldq) (4vec-concat 1 oldq 0)))
 :hints (("Goal" :in-theory (enable m5d-kv-read-response 4vec-?* 3vec-?*)))
 :rule-classes nil))
(defthmd m5d-routed-kv-register-captures-its-m1-row-or-frames
 (let ((row (m5d-rkv-row ell i j k)))
  (implies (and (booleanp v) (bitp bank) (bitp rx) (natp plane) (< plane 16)
                (m5d-rkv-reached prior rx (list 1 0 pc age i j k ell pos limit))
                (m5d-rkv-read-typing v bank prior rx))
   (equal (m5d-kv-raw-response-bit v bank plane (s14-public-native-high prior 1 rx))
          (if (and (m5d-rkv-read-active v pc age) (equal bank (m5d-rkv-bank ell)))
              (m5d-rkv-ram-bit v bank plane row prior)
            (m5d-kv-raw-response-bit v bank plane prior)))))
 :hints (("Goal" :use (m5d-every-native-registered-kv-bit-samples-its-prior-ram-or-holds
        m5d-real-kv-read-enabled-only-for-its-attention-instruction-and-depth m5d-real-kv-read-samples-its-scheduled-model-row
        (:instance m5d-rkv-response-when-enabled (row (m5d-kv-sampled-read-address v prior rx))
          (oldmem (m5d-kv-raw-register v bank plane prior)) (oldq (m5d-kv-raw-response-register v bank plane prior))))
  :in-theory (union-theories '(m5d-rkv-ram-bit m5d-kv-raw-response-bit m5d-kv-raw-response-register)
                    (theory 'minimal-theory)) :do-not-induct t)))

(defun m5d-rkv-issue-typing (v dsp prior rx)
 (let ((env (s14-public-native-base 1 rx prior)))
  (and (svex-env-boolmasks-ok env (m5d-rkv-check-mask nil 0 :run))
       (svex-env-boolmasks-ok env (m5d-rkv-check-mask v dsp :dsp))
       (svex-env-boolmasks-ok env (m5d-rkv-check-mask v dsp :ce)))))
(local (defthmd m5d-rkv-qualified-issue
 (implies (and (m5d-rkv-reached prior rx (list 1 0 pc age i j k ell pos limit)) (equal pc (if v 51 43)) (equal age 2)
               (m5d-rkv-issue-typing v dsp prior rx))
   (equal (svex-eval (m5d-rkv-dsp-clock v) (s14-public-native-base 1 rx prior)) 1))
 :hints (("Goal" :use (m5d-rkv-operating-guard
      (:instance m5d-rkv-coordinate-when-known (env (s14-public-native-base 1 rx prior)) (n 2) (s (list 1 0 pc age i j k ell pos limit))) (:instance m5d-rkv-coordinate-when-known (env (s14-public-native-base 1 rx prior)) (n 3) (s (list 1 0 pc age i j k ell pos limit))))
 :in-theory (union-theories '(m5d-rkv-dsp-clock m5d-rkv-read-active m5d-rkv-three-boolean-terms m5d-rkv-concrete-equality
      m5d-rkv-reached m5d-rkv-issue-typing m5d-vg-view-reads-the-actual-prior-registers m5d-rkv-nth-cons-numeral bitp
      (:e natp) (:e bitp) (:e <) (:e zp) (:e binary-+) svex-eval-of-quoted (:e svex-kind) (:e svex-quote->val) (:e equal))
        (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defun m5d-rkv-register-word (v bank n physical)
 (if (zp n) 0 (4vec-concat (1- n) (m5d-rkv-register-word v bank (1- n) physical)
                               (m5d-kv-raw-response-bit v bank (1- n) physical))))
(local (defthmd m5d-rkv-project-read-word
 (equal (svex-eval (m5d-rkv-word v bank n) (s14-public-native-base 1 rx prior)) (m5d-rkv-register-word v bank n prior))
 :hints (("Goal" :induct (m5d-rkv-word v bank n)
  :in-theory (e/d (m5d-rkv-word m5d-rkv-register-word m5d-rkv-one-bit-lookup m5d-kv-raw-response-bit
                  m5d-kv-q-old m5d-rkv-concat-variable-width) (m5d-kv-s14-path s14-public-native-base
         s14-public-register-key s14-public-limit-term 4vec-concat svex-var svex-eval svex-call svex-env-lookup))))))
(local (defthmd m5d-rkv-project-selected-word
 (let ((bank (m5d-rkv-selector v prior)))
  (implies (bitp bank)
   (equal (svex-eval (m5d-rkv-selected-word v) (s14-public-native-base 1 rx prior)) (m5d-rkv-register-word v bank 16 prior))))
 :hints (("Goal" :use ((:instance m5d-rkv-if-bit (env (s14-public-native-base 1 rx prior)) (g (s14-public-previous-term (list nil (m5d-kv-selector-name v) 1))) (a (m5d-rkv-word v 1 16)) (b (m5d-rkv-word v 0 16))))
   :in-theory (union-theories '(m5d-rkv-selected-word m5d-rkv-selector s14-public-previous-term m5d-rkv-project-read-word
                           m5d-rkv-one-bit-lookup bitp (:e bitp) car-cons cdr-cons) (theory 'minimal-theory)) :do-not-induct t))))
(defun m5d-rkv-signed-dsp-operand (word) (4vec-concat 36 (4vec-sign-ext 16 word) 0))
(local (defthmd m5d-rkv-sign-extend-for-issue
 (equal (svex-eval (s14-public-limit-term 36 (svex-call 'signx (list 16 term))) env)
        (m5d-rkv-signed-dsp-operand (svex-eval term env)))
 :hints (("Goal" :in-theory (enable m5d-rkv-signed-dsp-operand s14-public-limit-term svex-eval svexlist-eval svex-apply)))))
(local (defthmd m5d-rkv-observed-packed-bus
 (implies (m5d-kv-named-bits-present name n)
  (equal (svex-eval (m5d-kv-pre-word name n) (s14-public-native-base 1 rx prior))
     (m5d-kv-word-on-original-pins name n (m5d-kv-board-low prior rx))))
 :hints (("Goal" :induct (m5d-kv-named-bits-present name n)
   :in-theory (e/d (m5d-kv-named-bits-present m5d-kv-word-on-original-pins m5d-kv-pre-word
                    m5d-rkv-concat-variable-width m5d-kv-board-low m5d-kv-probe-bit m5d-kv-pre-pin
                    m5d-kv-specialization-respects-the-actual-native-parameter-environment
                    m5d-vg-probe-is-the-real-low-half-clock-contact)
                  (s14-machine-tables s14-native-half-clock svex-eval m5d-kv-contact-bit
                       m5d-vg-contact s14-public-native-base m5d-kv-specialize svex-call svex-lookup))))))

(assert-event (and (m5d-kv-named-bits-present (m5d-rkv-dsp-name nil "B") 36)
                   (m5d-kv-named-bits-present (m5d-rkv-dsp-name t "B") 36)
                   (svex-lookup (m5d-kv-contact-bit (m5d-rkv-dsp-name nil "CE") 0) (cadr (s14-machine-tables)))
                   (svex-lookup (m5d-kv-contact-bit (m5d-rkv-dsp-name t "CE") 0) (cadr (s14-machine-tables)))))
(defun m5d-rkv-issue-pin-word (dsp prior rx)
 (m5d-kv-word-on-original-pins (m5d-rkv-dsp-name (equal dsp 1) "B") 36 (m5d-kv-board-low prior rx)))
(defun m5d-rkv-issue-pin-enable (dsp prior rx)
 (svex-env-lookup (m5d-kv-contact-bit (m5d-rkv-dsp-name (equal dsp 1) "CE") 0) (m5d-kv-board-low prior rx)))
(defthmd m5d-real-kv-issue-operand-and-enable-on-both-multiplier-ports
 (let ((bank (m5d-rkv-selector v prior)) (pc (if v 51 43)))
  (implies (and (booleanp v) (bitp dsp) (bitp bank)
               (m5d-rkv-reached prior rx (list 1 0 pc 2 i j k ell pos limit)) (m5d-rkv-issue-typing v dsp prior rx))
     (and (equal (m5d-rkv-issue-pin-enable dsp prior rx) 1)
          (equal (m5d-rkv-issue-pin-word dsp prior rx) (m5d-rkv-signed-dsp-operand (m5d-rkv-register-word v bank 16 prior))))))
 :hints (("Goal" :cases ((equal dsp 1))
   :use ((:instance m5d-rkv-qualified-issue (pc (if v 51 43)) (age 2))
         (:instance m5d-all-physical-kv-read-and-issue-ports (env (s14-public-native-base 1 rx prior)) (bank dsp) (kind :dsp)) (:instance m5d-all-physical-kv-read-and-issue-ports (env (s14-public-native-base 1 rx prior)) (bank dsp) (kind :ce))
       (:instance m5d-kv-actual-probe-is-in-the-original-board-half-clock (name (m5d-kv-contact-bit (m5d-rkv-dsp-name (equal dsp 1) "CE") 0))))
 :in-theory (union-theories '(m5d-rkv-check-triple m5d-rkv-checked-case m5d-rkv-issue-typing m5d-rkv-issue-pin-word m5d-rkv-issue-pin-enable
     m5d-rkv-physical-issue-bus m5d-rkv-observed-packed-bus m5d-rkv-sign-extend-for-issue m5d-rkv-project-selected-word m5d-kv-probe-bit
     m5d-kv-board-low svex-rewrite-top-correct svex-eval-of-quoted (:e svex-kind) (:e svex-quote->val)
     (:e m5d-rkv-dsp-name) (:e m5d-kv-named-bits-present) (:e m5d-kv-contact-bit) (:e s14-machine-tables) (:e svex-lookup)
     (:e equal) (:e car) (:e cdr) (:e member-equal) bitp (:e bitp) car-cons cdr-cons) (theory 'minimal-theory))
     :do-not-induct t)))

(defun m5d-rkv-original-read-address (v n pins)
 (if (zp n) 0 (4vec-concat (1- n) (m5d-rkv-original-read-address v (1- n) pins)
                     (svex-env-lookup (m5d-kv-label-ra v (1- n)) pins))))
(defun m5d-rkv-all-address-pins-present (v n)
 (if (zp n) t (and (svex-lookup (m5d-kv-label-ra v (1- n)) (cadr (s14-machine-tables)))
                    (m5d-rkv-all-address-pins-present v (1- n)))))
(assert-event (and (m5d-rkv-all-address-pins-present nil 14) (m5d-rkv-all-address-pins-present t 14)
    (svex-lookup (m5d-kv-read-pin nil 0) (cadr (s14-machine-tables))) (svex-lookup (m5d-kv-read-pin nil 1) (cadr (s14-machine-tables)))
    (svex-lookup (m5d-kv-read-pin t 0) (cadr (s14-machine-tables))) (svex-lookup (m5d-kv-read-pin t 1) (cadr (s14-machine-tables)))))
(local (defthmd m5d-rkv-probe-address-pins
 (implies (m5d-rkv-all-address-pins-present v n)
  (equal (svex-eval (m5d-kv-read-pins v n) (s14-public-native-base 1 rx prior))
         (m5d-rkv-original-read-address v n (m5d-kv-board-low prior rx))))
 :hints (("Goal" :induct (m5d-rkv-all-address-pins-present v n)
   :in-theory (e/d (m5d-rkv-all-address-pins-present m5d-rkv-original-read-address m5d-kv-read-pins
                    m5d-rkv-concat-variable-width m5d-kv-board-low m5d-kv-pre-pin
                    m5d-kv-specialization-respects-the-actual-native-parameter-environment
                    m5d-vg-probe-is-the-real-low-half-clock-contact)
                  (s14-machine-tables s14-native-half-clock svex-eval m5d-kv-label-ra
                       m5d-vg-contact s14-public-native-base m5d-kv-specialize svex-call svex-lookup))))))

(local (defthmd m5d-rkv-the-four-enable-contacts
 (implies (and (booleanp v) (bitp bank)) (svex-lookup (m5d-kv-read-pin v bank) (cadr (s14-machine-tables))))
 :hints (("Goal" :cases ((equal v t) (equal bank 0))
   :in-theory (union-theories '(booleanp bitp (:e equal) (:e m5d-kv-read-pin) (:e svex-lookup)
     (:e s14-machine-tables) (:e car) (:e cdr)) (theory 'minimal-theory)) :do-not-induct t))))
(defthmd m5d-kv-actual-read-enable-is-the-original-bank-pin
 (implies (and (booleanp v) (bitp bank))
   (equal (m5d-kv-probe-bit (m5d-kv-read-pin v bank) prior rx)
          (svex-env-lookup (m5d-kv-read-pin v bank) (m5d-kv-board-low prior rx))))
 :hints (("Goal" :use (m5d-rkv-the-four-enable-contacts
                 (:instance m5d-kv-actual-probe-is-in-the-original-board-half-clock (name (m5d-kv-read-pin v bank))))
  :in-theory (union-theories '(m5d-kv-board-low) (theory 'minimal-theory)) :do-not-induct t)))
(defthmd m5d-kv-fetched-address-is-the-original-14-bit-read-bus
 (implies (and (booleanp v) (svex-env-boolmasks-ok (s14-public-native-base 1 rx prior) (m5d-rkv-check-mask v 0 :original-address)))
   (equal (m5d-kv-sampled-read-address v prior rx) (m5d-rkv-original-read-address v 14 (m5d-kv-board-low prior rx))))
 :hints (("Goal" :cases ((equal v t))
  :use ((:instance m5d-rkv-probe-address-pins (n 14)) (:instance m5d-all-physical-kv-read-and-issue-ports (bank 0) (kind :original-address) (env (s14-public-native-base 1 rx prior))))
  :in-theory (union-theories '(m5d-rkv-check-triple m5d-kv-read-port-triple m5d-rkv-checked-case m5d-kv-sampled-read-address
      m5d-rkv-probe-address-pins svex-rewrite-top-correct svex-eval-of-quoted (:e svex-kind) (:e svex-quote->val)
      booleanp (:e m5d-rkv-all-address-pins-present) (:e bitp) (:e member-equal) (:e equal) car-cons cdr-cons) (theory 'minimal-theory)) :do-not-induct t)))

