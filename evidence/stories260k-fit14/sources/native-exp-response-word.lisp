(in-package "SV")
(include-book "native-exp-response-projection" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (in-theory (disable s14-machine-tables (:e s14-machine-tables)
                  s14-fitted-exp-memory-input-term (:e s14-fitted-exp-memory-input-term)
                  s14-exp-native-lane-transfer-enabled s14-exp-lane-prior-term
                  m5d-vg-pack (:e m5d-vg-pack) m5d-vg-exp-contacts (:e m5d-vg-exp-contacts)
                  s14-assemble-fitted-exp-word (tau-system))))

(defun s14-exp-native-all-lanes-sample (lane count env)
  (declare (xargs :measure (nfix count)))
  (if (zp count) t
      (and (s14-fitted-exp-memory-input-term lane)
           (equal (svex-eval (s14-exp-native-lane-transfer-enabled lane) env) 1)
           (s14-exp-native-all-lanes-sample (1+ lane) (1- count) env))))

(defun s14-exp-native-observed-lane-values (lane count high)
  (declare (xargs :measure (nfix count)))
  (if (zp count) nil
      (cons (s14-exp-native-lane-registered-word lane high)
            (s14-exp-native-observed-lane-values (1+ lane) (1- count) high))))

(local
 (defthmd s14-exp-eval-of-the-packed-lane-terms
  (equal (svex-eval (s14-exp-rom-pack-lane-forms terms) env)
         (s14-assemble-fitted-exp-word (svexlist-eval terms env)))
  :hints (("Goal" :induct (s14-exp-rom-pack-lane-forms terms)
    :in-theory (e/d (s14-exp-rom-pack-lane-forms s14-assemble-fitted-exp-word
                         svexlist-eval svex-apply svex-eval-of-svex-call)
                    (4vec-concat))))))

(local
 (defthmd s14-exp-projected-term-is-a-bounded-lane-word
   (equal (svex-eval (s14-exp-lane-prior-term 4 lane "bp_reg_sync") high)
          (s14-exp-native-lane-registered-word lane high))
   :hints (("Goal" :in-theory (enable s14-exp-lane-prior-term s14-exp-native-lane-registered-word
             s14-public-limit-term svex-eval svexlist-eval svex-apply svex-env-fastlookup)))))

(local
 (defthmd s14-evaluation-of-registered-lanes-is-their-actual-physical-word
  (equal (svexlist-eval (s14-exp-registered-lane-forms lane count) high)
         (s14-exp-native-observed-lane-values lane count high))
  :hints (("Goal" :induct (s14-exp-registered-lane-forms lane count)
    :in-theory (enable s14-exp-registered-lane-forms s14-exp-native-observed-lane-values
                       svexlist-eval s14-exp-projected-term-is-a-bounded-lane-word)))))

(local
 (defthmd s14-exp-31-bit-projector-evaluates-to-the-low-response-width
   (equal (svex-eval (s14-public-limit-term 31 term) env)
          (4vec-concat 31 (svex-eval term env) 0))
   :hints (("Goal" :in-theory (enable s14-public-limit-term svexlist-eval svex-apply)))))

(defthmd s14-real-exp-word-is-the-31-bit-pack-of-the-eight-native-registers
   (equal (svex-eval (m5d-vg-pack (m5d-vg-exp-contacts 31)) high)
          (4vec-concat 31 (s14-assemble-fitted-exp-word
                                 (s14-exp-native-observed-lane-values 0 8 high)) 0))
   :hints (("Goal"
     :use ((:instance s14-the-31-actual-exponential-response-contacts-are-the-concatenated-rom-latches (env high))
           (:instance s14-evaluation-of-registered-lanes-is-their-actual-physical-word (lane 0) (count 8)))
     :in-theory (union-theories '( s14-exp-rom-concatenated-latches
                 s14-exp-31-bit-projector-evaluates-to-the-low-response-width
                 s14-exp-eval-of-the-packed-lane-terms)
                (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t)))
