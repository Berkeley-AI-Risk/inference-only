(in-package "SV")
(include-book "routed-command-step-registers" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (defthmd m5ds-start-width-projection
 (implies (member-equal width '(1 3 7 8 9))
  (equal (svex-eval (s14-public-limit-term width rhs) env) (4vec-concat width (svex-eval rhs env) 0)))
 :hints (("Goal" :in-theory (enable s14-public-limit-term svex-eval svexlist-eval svex-apply)))))
(local (defthmd m5ds-start-reg-projection
 (equal (svex-eval (svex-var name) env) (svex-env-lookup name env))
 :hints (("Goal" :in-theory (enable svex-eval)))))
(local (defthmd m5ds-start-actual-row-at-edge
 (implies (and (bitp rx) (member-equal (caddr row) '(1 3 7 8 9)))
   (equal (svex-eval (s14-public-previous-term row) (s14-public-native-high prior 1 rx))
          (svex-eval (s14-public-risen-term row) (s14-public-native-base 1 rx prior))))
 :hints (("Goal" :use ((:instance s14-public-fitted-register-on-the-real-rising-edge (rst 1) (name (cadr row))))
   :in-theory (union-theories '(s14-public-previous-term s14-public-risen-term m5ds-start-width-projection
       m5ds-start-reg-projection (:e bitp)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd m5ds-start-prior-projections
 (implies (member-equal (caddr row) '(1 3 7 8 9))
  (and (equal (svex-eval (s14-public-previous-term row) (s14-public-native-base 1 rx prior))
               (m5d-kv-entry-count (cadr row) (caddr row) prior))
       (equal (svex-eval (s14-public-previous-term row) prior) (m5d-kv-entry-count (cadr row) (caddr row) prior))))
 :hints (("Goal" :in-theory (union-theories '(s14-public-previous-term m5ds-start-width-projection m5ds-start-reg-projection
         m5d-kv-raw-previous-state-is-the-actual-delayed-register m5d-kv-entry-count) (theory 'minimal-theory)) :do-not-induct t))))
(local (defthmd m5ds-start-seven-bit-decrement
 (implies (integerp (svex-eval x env))
  (equal (svex-eval (s14-public-limit-term 7 (svex-call 'b- (list x 1))) env) (loghead 7 (1- (svex-eval x env)))))
 :hints (("Goal" :in-theory (enable s14-public-limit-term svex-eval svexlist-eval svex-apply
       4vec-minus 4vec-concat 2vec-p 2vec->val 4vec->upper 4vec->lower)))))
(local (defthmd m5ds-original-launch-establishes-the-physical-decode-and-typing
 (let ((rx (cadr pins)))
  (implies (and (bitp rx) (equal (car pins) 1) (s14-native-legal-control-statep prior) (m5ds-five-previous-owner-fields prior ref)
            (equal (acl2::m5ds-phase pins ref) :launch))
   (and (equal (svex-eval (m5ds-start-term) (s14-public-native-base 1 rx prior)) 1)
        (svex-env-boolmasks-ok (s14-public-native-base 1 rx prior) *s14-fitted-completion-inputs*) (integerp (m5d-kv-entry-length prior)))))
 :hints (("Goal" :use (m5ds-accepted-native-step-decoder-is-the-original-m1-launch-phase
       (:instance m5ds-raw-step-decoder-is-the-native-original-command (rx (cadr pins)))
       (:instance s14-typed-native-control-registers-supply-every-owner-input-mask (rst 1) (rx (cadr pins))))
    :in-theory (union-theories '(s14-native-legal-control-statep s14-fitted-owner-inputs-known m5ds-five-previous-owner-fields
                        (:e bitp) (:t len)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd m5ds-start-rise-view-of-words
 (implies (and (bitp rx) (m5d-vg-field-widths rows))
  (equal (svexlist-eval (m5d-vg-fitted-terms rows) (s14-public-native-base 1 rx prior))
         (s14-public-read-fields rows (s14-public-native-high prior 1 rx))))
 :hints (("Goal" :induct (m5d-vg-field-widths rows) :in-theory (union-theories '(m5d-vg-field-widths m5d-vg-fitted-terms
   s14-public-read-fields svexlist-eval m5ds-start-actual-row-at-edge car-cons cdr-cons (:e svexlist-eval))
   (theory 'minimal-theory))))))
(local (defthmd m5ds-start-view-is-an-exact-list
 (equal (len (s14-public-read-fields rows physical)) (len rows))
 :hints (("Goal" :induct (len rows) :in-theory (e/d (s14-public-read-fields) (s14-public-previous-term svex-eval))))))
(local (defthmd m5ds-words-of-cursor-view
 (equal (len (m5d-vg-cursor-view physical)) 10)
 :hints (("Goal" :in-theory (union-theories '(m5d-vg-cursor-view m5ds-start-view-is-an-exact-list (:e len)) (theory 'minimal-theory))))))
(local (defthmd m5ds-eval-nth-in-expression-list
 (implies (and (natp i) (< i (len terms))) (equal (svex-eval (nth i terms) env) (nth i (svexlist-eval terms env))))
 :hints (("Goal" :induct (nth i terms) :in-theory (enable svexlist-eval nth)))))
(local (defthmd m5ds-fitted-fields-length (equal (len (m5d-vg-fitted-terms rows)) (len rows))
 :hints (("Goal" :induct (len rows) :in-theory (e/d (m5d-vg-fitted-terms) (s14-public-risen-term))))))
(local (defthmd m5ds-nth-start-word-is-from-the-actual-high-cursor
 (implies (and (natp i) (< i 10) (bitp rx))
  (equal (svex-eval (m5d-kv-entry-actual i) (s14-public-native-base 1 rx prior))
         (nth i (m5d-vg-cursor-view (s14-public-native-high prior 1 rx)))))
 :hints (("Goal" :use ((:instance m5ds-start-rise-view-of-words (rows *m5d-vg-cursor-fields*)))
   :in-theory (union-theories '(m5d-kv-entry-actual m5d-vg-cursor-view m5ds-eval-nth-in-expression-list
         m5ds-fitted-fields-length (:e len) (:e m5d-vg-field-widths)) (theory 'minimal-theory)) :do-not-induct t))))
(local (defthmd m5ds-real-clock-base-retains-each-saved-word
 (equal (m5d-kv-entry-count name width (s14-public-native-base 1 rx prior)) (m5d-kv-entry-count name width prior))
 :hints (("Goal" :in-theory (union-theories '(m5d-kv-entry-count m5d-kv-raw-previous-state-is-the-actual-delayed-register)
                   (theory 'minimal-theory))))))
(local (defthmd m5ds-physical-expected-saved-words
 (let ((env (s14-public-native-base 1 rx prior)))
  (and (equal (svex-eval (m5d-kv-entry-cache-term) env) (m5d-kv-entry-cached prior))
       (equal (svex-eval (m5d-kv-entry-length-term) env) (m5d-kv-entry-length prior))))
 :hints (("Goal" :in-theory (union-theories '(m5d-kv-entry-cache-term m5d-kv-entry-length-term m5ds-start-prior-projections m5ds-real-clock-base-retains-each-saved-word
   m5d-kv-entry-cached m5d-kv-entry-length (:e car) (:e cdr) (:e member-equal)) (theory 'minimal-theory))))))
(local (defthmd m5ds-expected-fault-is-from-the-prior-cursor
 (equal (svex-eval (nth 1 (m5d-vg-prior-terms *m5d-vg-cursor-fields*)) (s14-public-native-base 1 rx prior))
        (nth 1 (m5d-vg-cursor-view prior)))
 :hints (("Goal" :in-theory (union-theories '(m5d-vg-prior-terms m5d-vg-cursor-view s14-public-read-fields
       m5ds-start-prior-projections m5ds-real-clock-base-retains-each-saved-word nth (:e zp) (:e binary-+) (:e car) (:e cdr) (:e endp) car-cons cdr-cons
       (:e member-equal)) (theory 'minimal-theory)) :do-not-induct t))))
(local (defthmd m5ds-start-view-ten-taps
 (equal (m5d-vg-cursor-view physical) (list (nth 0 (m5d-vg-cursor-view physical)) (nth 1 (m5d-vg-cursor-view physical)) (nth 2 (m5d-vg-cursor-view physical)) (nth 3 (m5d-vg-cursor-view physical)) (nth 4 (m5d-vg-cursor-view physical)) (nth 5 (m5d-vg-cursor-view physical)) (nth 6 (m5d-vg-cursor-view physical)) (nth 7 (m5d-vg-cursor-view physical)) (nth 8 (m5d-vg-cursor-view physical)) (nth 9 (m5d-vg-cursor-view physical))))
 :hints (("Goal" :in-theory (union-theories '(m5d-vg-cursor-view s14-public-read-fields 
     nth (:e zp) (:e binary-+) (:e car) (:e cdr) (:e endp) car-cons cdr-cons (:e s14-public-read-fields)) (theory 'minimal-theory)) :do-not-induct t))))
(local (defthmd m5ds-fitted-launch-loads-the-raw-native-cursor
 (let ((s (m5d-vg-cursor-view prior)) (length (m5d-kv-entry-length prior)))
  (implies (and (bitp rx) (integerp length)
       (equal (svex-eval (m5ds-start-term) (s14-public-native-base 1 rx prior)) 1)
       (svex-env-boolmasks-ok (s14-public-native-base 1 rx prior) *s14-fitted-completion-inputs*))
     (equal (m5d-vg-cursor-view (s14-public-native-high prior 1 rx))
         (list 1 (nth 1 s) 0 0 0 0 0 0 (m5d-kv-entry-cached prior) (loghead 7 (1- length))))))
 :hints (("Goal" :use ((:instance m5ds-start-view-ten-taps (physical (s14-public-native-high prior 1 rx)))        (:instance m5ds-actual-step-loads-busy (env (s14-public-native-base 1 rx prior)))
       (:instance m5ds-actual-step-loads-fault (env (s14-public-native-base 1 rx prior)))
       (:instance m5ds-actual-step-loads-pc (env (s14-public-native-base 1 rx prior)))
       (:instance m5ds-actual-step-loads-age (env (s14-public-native-base 1 rx prior)))
       (:instance m5ds-actual-step-loads-ii (env (s14-public-native-base 1 rx prior)))
       (:instance m5ds-actual-step-loads-jj (env (s14-public-native-base 1 rx prior)))
       (:instance m5ds-actual-step-loads-kk (env (s14-public-native-base 1 rx prior)))
       (:instance m5ds-actual-step-loads-layer (env (s14-public-native-base 1 rx prior)))
       (:instance m5ds-actual-step-loads-first-position (env (s14-public-native-base 1 rx prior)))
       (:instance m5ds-actual-step-loads-last-position (env (s14-public-native-base 1 rx prior))))
    :in-theory (union-theories '(m5ds-nth-start-word-is-from-the-actual-high-cursor m5d-kv-entry-expected
      m5ds-expected-fault-is-from-the-prior-cursor m5ds-physical-expected-saved-words m5ds-start-seven-bit-decrement
      (:e nfix) (:e natp) (:e <) (:e equal) svex-eval-of-quoted (:e svex-kind) (:e svex-quote->val)) (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))
(defthmd m5ds-m1-step-loads-all-ten-actual-cursor-fields-without-any-arithmetic-status-precondition
 (let ((rx (cadr pins)) (s (m5d-vg-cursor-view prior)) (length (m5d-kv-entry-length prior)))
  (implies (and (bitp rx) (equal (car pins) 1) (s14-native-legal-control-statep prior)
            (m5ds-five-previous-owner-fields prior ref) (equal (acl2::m5ds-phase pins ref) :launch))
     (equal (m5d-vg-cursor-view (s14-public-native-high prior 1 rx))
         (list 1 (nth 1 s) 0 0 0 0 0 0 (m5d-kv-entry-cached prior) (loghead 7 (1- length))))))
 :hints (("Goal" :use (m5ds-original-launch-establishes-the-physical-decode-and-typing
               (:instance m5ds-fitted-launch-loads-the-raw-native-cursor (rx (cadr pins))))
     :in-theory (theory 'minimal-theory) :do-not-induct t)))
