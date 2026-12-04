(in-package "SV")
(include-book "routed-kv-entry-ports" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (defthmd m5d-entry-old-terms-agree
 (equal (svexlist-eval (m5d-vg-prior-terms rows) env) (s14-public-read-fields rows env))
 :hints (("Goal" :induct (m5d-vg-prior-terms rows)
   :in-theory (e/d (m5d-vg-prior-terms s14-public-read-fields svexlist-eval) (s14-public-previous-term))))))
(local (defthmd m5d-entry-limited-projection
 (implies (member-equal width '(1 3 7 8 9))
   (equal (svex-eval (s14-public-limit-term width rhs) env)
          (4vec-concat width (svex-eval rhs env) 0)))
 :hints (("Goal" :in-theory (enable s14-public-limit-term svex-eval svexlist-eval svex-apply)))))
(local (defthmd m5d-entry-svar-projection
 (equal (svex-eval (svex-var name) env) (svex-env-lookup name env))
 :hints (("Goal" :in-theory (enable svex-eval)))))
(local (defthmd m5d-entry-next-field-is-native-half-clock
 (implies (and (bitp rst) (bitp rx) (member-equal (caddr row) '(1 3 7 8 9)))
   (equal (svex-eval (s14-public-previous-term row) (s14-public-native-high prior rst rx))
          (svex-eval (s14-public-risen-term row) (s14-public-native-base rst rx prior))))
 :hints (("Goal" :use ((:instance s14-public-fitted-register-on-the-real-rising-edge (name (cadr row))))
   :in-theory (union-theories '(s14-public-previous-term s14-public-risen-term
                          m5d-entry-limited-projection m5d-entry-svar-projection)
                     (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd m5d-entry-raised-terms-agree
 (implies (and (bitp rst) (bitp rx) (m5d-vg-field-widths rows))
  (equal (s14-public-read-fields rows (s14-public-native-high prior rst rx))
         (svexlist-eval (m5d-vg-fitted-terms rows) (s14-public-native-base rst rx prior))))
 :hints (("Goal" :induct (m5d-vg-field-widths rows)
  :in-theory (union-theories '(m5d-vg-field-widths s14-public-read-fields m5d-vg-fitted-terms
     m5d-entry-next-field-is-native-half-clock svexlist-eval car-cons cdr-cons (:e svexlist-eval))
      (theory 'minimal-theory))))))
(local (defthmd m5d-entry-nth-of-expressions
 (implies (and (natp i) (< i (len terms)))
    (equal (svex-eval (nth i terms) env) (nth i (svexlist-eval terms env))))
 :hints (("Goal" :induct (nth i terms) :in-theory (enable svexlist-eval nth)))))
(local (defthmd m5d-entry-take-ten
 (equal (take 10 x) (list (nth 0 x) (nth 1 x) (nth 2 x) (nth 3 x) (nth 4 x) (nth 5 x) (nth 6 x) (nth 7 x) (nth 8 x) (nth 9 x)))
 :hints (("Goal" :expand ((:free (x) (take 0 x)) (:free (x) (take 1 x)) (:free (x) (take 2 x)) (:free (x) (take 3 x)) (:free (x) (take 4 x)) (:free (x) (take 5 x)) (:free (x) (take 6 x)) (:free (x) (take 7 x)) (:free (x) (take 8 x)) (:free (x) (take 9 x)) (:free (x) (take 10 x))
                         (:free (x) (nth 0 x)) (:free (x) (nth 1 x)) (:free (x) (nth 2 x)) (:free (x) (nth 3 x)) (:free (x) (nth 4 x)) (:free (x) (nth 5 x)) (:free (x) (nth 6 x)) (:free (x) (nth 7 x)) (:free (x) (nth 8 x)) (:free (x) (nth 9 x)))
    :in-theory (enable take nth)
    :do-not-induct t))))
(local (defthm m5d-entry-ten-terms-are-all-words
 (implies (equal (len terms) 10)
   (equal (svexlist-eval terms env) (list (svex-eval (nth 0 terms) env)
    (svex-eval (nth 1 terms) env)
    (svex-eval (nth 2 terms) env)
    (svex-eval (nth 3 terms) env)
    (svex-eval (nth 4 terms) env)
    (svex-eval (nth 5 terms) env)
    (svex-eval (nth 6 terms) env)
    (svex-eval (nth 7 terms) env)
    (svex-eval (nth 8 terms) env)
    (svex-eval (nth 9 terms) env))))
 :hints (("Goal" :use ((:instance m5d-entry-take-ten (x (svexlist-eval terms env))))
  :in-theory (e/d (m5d-entry-nth-of-expressions acl2::take-of-len-free)
                   (svexlist-eval nth svex-eval take)) :do-not-induct t)) :rule-classes nil))
(defun m5d-kv-entry-count (name width physical)
 (4vec-concat width (svex-env-lookup (s14-public-register-key name) physical) 0))
(defun m5d-kv-entry-cached (physical) (m5d-kv-entry-count "cached" 7 physical))
(defun m5d-kv-entry-length (physical) (m5d-kv-entry-count "length" 8 physical))
(defun m5d-kv-entry-busy-rise (prior rx)
 (and (equal (car (m5d-vg-cursor-view prior)) 0)
      (equal (car (m5d-vg-cursor-view (s14-public-native-high prior 1 rx))) 1)))
(defun m5d-kv-entry-typing (prior rx)
 (let ((env (s14-public-native-base 1 rx prior)))
  (and (svex-env-boolmasks-ok env (m5d-kv-entry-length-mask))
       (svex-env-boolmasks-ok env (m5d-kv-entry-mask 0))
       (svex-env-boolmasks-ok env (m5d-kv-entry-mask 1))
       (svex-env-boolmasks-ok env (m5d-kv-entry-mask 2))
       (svex-env-boolmasks-ok env (m5d-kv-entry-mask 3))
       (svex-env-boolmasks-ok env (m5d-kv-entry-mask 4))
       (svex-env-boolmasks-ok env (m5d-kv-entry-mask 5))
       (svex-env-boolmasks-ok env (m5d-kv-entry-mask 6))
       (svex-env-boolmasks-ok env (m5d-kv-entry-mask 7))
       (svex-env-boolmasks-ok env (m5d-kv-entry-mask 8))
       (svex-env-boolmasks-ok env (m5d-kv-entry-mask 9)))))
(local (defthmd m5d-kv-saved-counts-are-original-service-registers
 (let ((env (s14-public-native-base 1 rx prior)))
  (and (equal (svex-eval (m5d-kv-entry-cache-term) env) (m5d-kv-entry-cached prior))
       (equal (svex-eval (m5d-kv-entry-length-term) env) (m5d-kv-entry-length prior))))
 :hints (("Goal" :in-theory (union-theories '(m5d-kv-entry-cache-term m5d-kv-entry-length-term
       m5d-kv-entry-cached m5d-kv-entry-length m5d-kv-entry-count s14-public-previous-term
       m5d-entry-limited-projection m5d-entry-svar-projection m5d-kv-raw-previous-state-is-the-actual-delayed-register
       (:e member-equal) (:e car) (:e cdr)) (theory 'minimal-theory)) :do-not-induct t))))
(local (defthmd m5d-kv-entry-comparison
 (equal (svex-eval (m5d-vg-test '=== a b) env) (if (equal (svex-eval a env) (svex-eval b env)) 1 0))
 :hints (("Goal" :in-theory (enable m5d-vg-test s14-public-limit-term svex-eval svexlist-eval svex-apply
                            4vec-=== 4vec-equiv 4vec-concat bool->vec)))))
(local (defthmd m5d-kv-entry-both-predicates
 (implies (and (bitp (svex-eval a env)) (bitp (svex-eval b env)))
  (equal (svex-eval (m5d-vg-all (list a b)) env)
       (if (and (equal (svex-eval a env) 1) (equal (svex-eval b env) 1)) 1 0)))
 :hints (("Goal" :in-theory (enable m5d-vg-all svex-eval svexlist-eval svex-apply bitp 4vec-bitand)))))
(local (defthmd m5d-kv-entry-first-expression-is-first-value
 (implies (consp xs) (equal (svex-eval (car xs) env) (car (svexlist-eval xs env))))
 :hints (("Goal" :in-theory (enable svexlist-eval)))))
(local (defthmd m5d-entry-lengths-and-conses
 (and (equal (consp (m5d-vg-prior-terms rows)) (consp rows)) (equal (consp (m5d-vg-fitted-terms rows)) (consp rows))
      (equal (len (m5d-vg-prior-terms rows)) (len rows)) (equal (len (m5d-vg-fitted-terms rows)) (len rows)))
 :hints (("Goal" :induct (len rows) :in-theory (e/d (m5d-vg-fitted-terms m5d-vg-prior-terms)
             (s14-public-risen-term s14-public-previous-term))))))
(local (defthmd m5d-entry-new-is-native-high-view
 (implies (bitp rx)
  (equal (svexlist-eval (m5d-vg-fitted-terms *m5d-vg-cursor-fields*) (s14-public-native-base 1 rx prior))
         (m5d-vg-cursor-view (s14-public-native-high prior 1 rx))))
 :hints (("Goal" :use ((:instance m5d-entry-raised-terms-agree (rows *m5d-vg-cursor-fields*) (rst 1)))
     :in-theory (union-theories '(m5d-vg-cursor-view (:e m5d-vg-field-widths) (:e bitp)) (theory 'minimal-theory))))))
(local (defthmd m5d-entry-old-is-prior-view
 (equal (svexlist-eval (m5d-vg-prior-terms *m5d-vg-cursor-fields*) (s14-public-native-base 1 rx prior)) (m5d-vg-cursor-view prior))
 :hints (("Goal" :use ((:instance m5d-vg-view-reads-the-actual-prior-registers (rst 1))
             (:instance m5d-entry-old-terms-agree (rows *m5d-vg-cursor-fields*) (env (s14-public-native-base 1 rx prior))))
   :in-theory (union-theories '(m5d-vg-cursor-view) (theory 'minimal-theory))))))
(local (defthmd m5d-kv-entry-active-on-actual-busy-rise
 (implies (and (bitp rx) (m5d-kv-entry-busy-rise prior rx))
    (equal (svex-eval (m5d-kv-entry-guard) (s14-public-native-base 1 rx prior)) 1))
 :hints (("Goal" :in-theory (union-theories '(m5d-kv-entry-guard m5d-kv-entry-busy-rise m5d-kv-entry-first-expression-is-first-value
     m5d-entry-old-is-prior-view m5d-entry-new-is-native-high-view m5d-entry-lengths-and-conses
     m5d-kv-entry-both-predicates m5d-kv-entry-comparison bitp (:e bitp) (:e consp) (:e equal)
     svex-eval-of-quoted (:e svex-kind) (:e svex-quote->val)) (theory 'minimal-theory)) :do-not-induct t))))

(local (defthmd m5d-entry-actual-fault
 (equal (svex-eval (nth 1 (m5d-vg-prior-terms *m5d-vg-cursor-fields*)) (s14-public-native-base 1 rx prior))
        (nth 1 (m5d-vg-cursor-view prior)))
 :hints (("Goal" :use ((:instance m5d-entry-nth-of-expressions (i 1) (terms (m5d-vg-prior-terms *m5d-vg-cursor-fields*))
                 (env (s14-public-native-base 1 rx prior))))
   :in-theory (union-theories '(m5d-entry-old-is-prior-view m5d-entry-lengths-and-conses (:e len) (:e <) (:e natp))
             (theory 'minimal-theory)) :do-not-induct t))))
(local (defthmd m5d-entry-less-is-numeric
 (implies (and (integerp (svex-eval a env)) (integerp (svex-eval b env)))
   (equal (svex-eval (m5d-vg-test '< a b) env) (if (< (svex-eval a env) (svex-eval b env)) 1 0)))
 :hints (("Goal" :in-theory (enable m5d-vg-test s14-public-limit-term svex-eval svexlist-eval svex-apply
                          4vec-< 2vec-p 2vec->val 4vec->upper 4vec->lower 4vec-concat bool->vec)))))
(local (defthmd m5d-entry-seven-bit-decrement
 (implies (integerp (svex-eval x env))
  (equal (svex-eval (s14-public-limit-term 7 (svex-call 'b- (list x 1))) env) (loghead 7 (1- (svex-eval x env)))))
 :hints (("Goal" :in-theory (enable s14-public-limit-term svex-eval svexlist-eval svex-apply
       4vec-minus 4vec-concat 2vec-p 2vec->val 4vec->upper 4vec->lower)))))
(defthmd m5d-the-original-busy-rise-implies-a-service-length-between-one-and-128
 (let ((length (m5d-kv-entry-length prior)))
  (implies (and (bitp rx) (m5d-kv-entry-busy-rise prior rx) (integerp length) (m5d-kv-entry-typing prior rx))
   (and (< 0 length) (< length 129))))
 :hints (("Goal" :use (m5d-kv-entry-active-on-actual-busy-rise
     (:instance m5d-kv-entry-authorized-length (env (s14-public-native-base 1 rx prior))))
  :in-theory (union-theories '(m5d-kv-entry-useful-length m5d-kv-entry-typing m5d-kv-entry-both-predicates m5d-entry-less-is-numeric
       m5d-kv-saved-counts-are-original-service-registers bitp (:e bitp) (:e integerp)
       svex-eval-of-quoted (:e svex-kind) (:e svex-quote->val) (:e equal)) (theory 'minimal-theory)) :do-not-induct t)))
(defthmd m5d-the-original-busy-rise-initializes-all-ten-routed-cursor-words
 (let ((length (m5d-kv-entry-length prior)) (cached (m5d-kv-entry-cached prior))
       (fault (nth 1 (m5d-vg-cursor-view prior))) (high (s14-public-native-high prior 1 rx)))
  (implies (and (bitp rx) (m5d-kv-entry-busy-rise prior rx) (integerp length) (m5d-kv-entry-typing prior rx))
    (equal (m5d-vg-cursor-view high) (list 1 fault 0 0 0 0 0 0 cached (loghead 7 (1- length))))))
 :hints (("Goal" :use (m5d-kv-entry-active-on-actual-busy-rise
   (:instance m5d-entry-ten-terms-are-all-words (terms (m5d-vg-fitted-terms *m5d-vg-cursor-fields*)) (env (s14-public-native-base 1 rx prior)))
   (:instance m5d-kv-at-entry-busy (env (s14-public-native-base 1 rx prior)))
   (:instance m5d-kv-at-entry-fault (env (s14-public-native-base 1 rx prior)))
   (:instance m5d-kv-at-entry-pc (env (s14-public-native-base 1 rx prior)))
   (:instance m5d-kv-at-entry-age (env (s14-public-native-base 1 rx prior)))
   (:instance m5d-kv-at-entry-i (env (s14-public-native-base 1 rx prior)))
   (:instance m5d-kv-at-entry-j (env (s14-public-native-base 1 rx prior)))
   (:instance m5d-kv-at-entry-k (env (s14-public-native-base 1 rx prior)))
   (:instance m5d-kv-at-entry-ell (env (s14-public-native-base 1 rx prior)))
   (:instance m5d-kv-at-entry-first (env (s14-public-native-base 1 rx prior)))
   (:instance m5d-kv-at-entry-limit (env (s14-public-native-base 1 rx prior))))
  :in-theory (union-theories '(m5d-kv-entry-typing m5d-kv-entry-actual m5d-kv-entry-expected m5d-entry-seven-bit-decrement m5d-entry-actual-fault
       m5d-kv-saved-counts-are-original-service-registers m5d-entry-new-is-native-high-view m5d-entry-lengths-and-conses
       (:e equal) (:e nfix) (:e len) (:e natp) svex-eval-of-quoted (:e svex-kind) (:e svex-quote->val))
       (theory 'minimal-theory)) :do-not-induct t)))
(local (defthmd m5d-entry-length-has-a-real-seven-bit-last-slot
 (implies (and (integerp length) (< 0 length) (< length 129) (unsigned-byte-p 7 cached) (< cached length))
   (and (unsigned-byte-p 7 (1- length)) (equal (loghead 7 (1- length)) (1- length)) (<= cached (1- length))))
 :hints (("Goal" :in-theory (enable unsigned-byte-p)))))
(defthmd m5d-accepted-physical-step-enters-the-exact-cached-range-and-preserves-all-prior-words
 (b* ((hi (s14-public-native-high prior 1 rx)) (cursor (m5d-vg-cursor-view hi))
      (old (m5d-vg-cursor-view prior)) (length (m5d-kv-entry-length prior)) (cached (m5d-kv-entry-cached prior))
      (frontier (* 320 cached)))
  (implies (and (bitp rx) (m5d-kv-entry-busy-rise prior rx) (equal (nth 1 old) 0)
     (integerp length) (unsigned-byte-p 7 cached) (< cached length) (m5d-kv-entry-typing prior rx)
     (m5d-rkv-idle-typing prior rx) (m5d-rkv-valid-prefix frontier prior ram))
   (and (equal cursor (list 1 0 0 0 0 0 0 0 cached (1- length)))
        (s14-progress-domain cursor) (equal (acl2::m5d-ordinal-at-clock cursor) frontier)
        (m5d-rkv-valid-prefix (acl2::m5d-ordinal-at-clock cursor) hi ram))))
 :hints (("Goal" :use (m5d-the-original-busy-rise-implies-a-service-length-between-one-and-128
    m5d-the-original-busy-rise-initializes-all-ten-routed-cursor-words
    (:instance m5d-entry-length-has-a-real-seven-bit-last-slot (length (m5d-kv-entry-length prior)) (cached (m5d-kv-entry-cached prior)))
    (:instance s14-accepted-range-enters-progress-domain (first (m5d-kv-entry-cached prior)) (limit (1- (m5d-kv-entry-length prior))))
    (:instance acl2::m5d-cache-frontier-is-zero-effort-at-cached-entry (acl2::first (m5d-kv-entry-cached prior)) (acl2::limit (1- (m5d-kv-entry-length prior))))
    (:instance m5d-physical-idle-edges-preserve-the-valid-native-cache-for-the-next-cached-step
      (f (* 320 (m5d-kv-entry-cached prior))) (new-f (* 320 (m5d-kv-entry-cached prior)))))
  :in-theory (union-theories '(m5d-kv-entry-busy-rise) (theory 'minimal-theory)) :do-not-induct t)))

