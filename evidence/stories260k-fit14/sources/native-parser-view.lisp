(in-package "SV")
(include-book "native-public-parser" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-public-receiver" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))

(defund s14-native-parser-view (registers)
  (s14-public-read-fields *s14-public-parser-state* registers))

(defund s14-native-parser-source-inputs (env)
  (svex-alist-eval (s14-public-parser-sources) env))

(local (defthmd s14-native-parser-projects-its-five-rise-forms
 (implies (member-equal i '(0 1 2 3 4))
   (equal (car (s14-public-service-pair :parser i))
          (s14-public-risen-term (nth i *s14-public-parser-state*))))
 :hints (("Goal" :cases ((equal i 0) (equal i 1) (equal i 2) (equal i 3) (equal i 4))
          :in-theory (union-theories '(member-equal (:e s14-public-service-pair) (:e s14-public-risen-term)
                       (:e nth) (:e car) (:e natp) (:e <))
                     (theory 'minimal-theory))) )))

(local (defthmd s14-native-source-parser-word-projection
 (equal (svex-eval (cadr (s14-public-service-pair :parser i)) env)
        (svex-eval (nth i *s14-parser-eqs*) (s14-native-parser-source-inputs env)))
 :hints (("Goal" :in-theory (union-theories '(s14-public-service-pair s14-native-parser-source-inputs
        svex-rewrite-top-correct svex-eval-of-svex-subst car-cons cdr-cons (:e equal))
        (theory 'minimal-theory)) :do-not-induct t))))

(local (defthmd s14-native-parser-source-word-at-index
 (implies (and (natp i) (< i (len terms)))
  (equal (svex-eval (nth i terms) env) (nth i (svexlist-eval terms env))))
 :hints (("Goal" :induct (nth i terms) :in-theory (enable svexlist-eval nth)))))

(defund s14-native-parser-predicted-state (env)
  (let ((words (svexlist-eval *s14-parser-eqs* (s14-native-parser-source-inputs env))))
    (list (nth 0 words) (nth 1 words) (nth 2 words) (nth 3 words) (nth 4 words))))

(defthmd s14-native-parser-next-state-is-the-five-source-words
 (implies (and (bitp rst) (bitp rx)
               (svex-env-boolmasks-ok (s14-public-native-base rst rx prior) *s14-public-parser-masks*))
   (equal (s14-native-parser-view (s14-public-native-high prior rst rx))
          (s14-native-parser-predicted-state (s14-public-native-base rst rx prior))))
 :hints (("Goal"
   :use (
     (:instance s14-fitted-parser-index-transition (env (s14-public-native-base rst rx prior)))
     (:instance s14-native-parser-projects-its-five-rise-forms (i 0))
     (:instance s14-public-real-raised-field-value (row (nth 0 *s14-public-parser-state*)))
     (:instance s14-native-source-parser-word-projection (i 0) (env (s14-public-native-base rst rx prior)))
     (:instance s14-native-parser-source-word-at-index (i 0) (terms *s14-parser-eqs*)
         (env (s14-native-parser-source-inputs (s14-public-native-base rst rx prior))))
     (:instance s14-fitted-parser-opcode-transition (env (s14-public-native-base rst rx prior)))
     (:instance s14-native-parser-projects-its-five-rise-forms (i 1))
     (:instance s14-public-real-raised-field-value (row (nth 1 *s14-public-parser-state*)))
     (:instance s14-native-source-parser-word-projection (i 1) (env (s14-public-native-base rst rx prior)))
     (:instance s14-native-parser-source-word-at-index (i 1) (terms *s14-parser-eqs*)
         (env (s14-native-parser-source-inputs (s14-public-native-base rst rx prior))))
     (:instance s14-fitted-parser-low-transition (env (s14-public-native-base rst rx prior)))
     (:instance s14-native-parser-projects-its-five-rise-forms (i 2))
     (:instance s14-public-real-raised-field-value (row (nth 2 *s14-public-parser-state*)))
     (:instance s14-native-source-parser-word-projection (i 2) (env (s14-public-native-base rst rx prior)))
     (:instance s14-native-parser-source-word-at-index (i 2) (terms *s14-parser-eqs*)
         (env (s14-native-parser-source-inputs (s14-public-native-base rst rx prior))))
     (:instance s14-fitted-parser-high-transition (env (s14-public-native-base rst rx prior)))
     (:instance s14-native-parser-projects-its-five-rise-forms (i 3))
     (:instance s14-public-real-raised-field-value (row (nth 3 *s14-public-parser-state*)))
     (:instance s14-native-source-parser-word-projection (i 3) (env (s14-public-native-base rst rx prior)))
     (:instance s14-native-parser-source-word-at-index (i 3) (terms *s14-parser-eqs*)
         (env (s14-native-parser-source-inputs (s14-public-native-base rst rx prior))))
     (:instance s14-fitted-parser-checksum-transition (env (s14-public-native-base rst rx prior)))
     (:instance s14-native-parser-projects-its-five-rise-forms (i 4))
     (:instance s14-public-real-raised-field-value (row (nth 4 *s14-public-parser-state*)))
     (:instance s14-native-source-parser-word-projection (i 4) (env (s14-public-native-base rst rx prior)))
     (:instance s14-native-parser-source-word-at-index (i 4) (terms *s14-parser-eqs*)
         (env (s14-native-parser-source-inputs (s14-public-native-base rst rx prior)))))
   :in-theory (union-theories '(s14-native-parser-view s14-native-parser-predicted-state s14-public-read-fields
         (:e nth) (:e len) (:e natp) (:e <) (:e member-equal)
         (:e car) (:e cdr) car-cons cdr-cons endp)
         (theory 'minimal-theory))
   :do-not-induct t)))
