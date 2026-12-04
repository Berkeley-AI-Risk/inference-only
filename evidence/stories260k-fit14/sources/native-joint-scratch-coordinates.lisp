(in-package "SV")
(include-book "native-joint-effect-coordinates" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-scratch-m1-operand" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(local
 (defthmd s14-scratch-live-zero-based-delay-slice-is-a-concat
   (implies (and (natp width) (4vec-p word))
     (equal (4vec-part-select 0 width word) (4vec-concat width word 0)))
   :hints (("Goal" :in-theory (enable 4vec-part-select 4vec-rsh 4vec-shift-core
             4vec-zero-ext 4vec-concat 2vec-p 4vec 4vec-p 4vec->upper 4vec->lower)
                    :do-not-induct t))))

(local
 (defthmd s14-scratch-live-counter-is-the-corresponding-cursor-delay-term
   (implies (member-equal width '(3 7 8 9))
     (equal (svex-eval (s14-scratch-native-low-word name width) env)
            (svex-eval (s14-public-previous-term (list label name width)) env)))
   :hints (("Goal"
     :use ((:instance s14-scratch-live-zero-based-delay-slice-is-a-concat
              (word (svex-env-lookup (s14-public-register-key name) env))))
     :in-theory (e/d (s14-scratch-native-low-word s14-public-previous-term
            s14-public-register-key s14-public-limit-term member-equal svex-eval svexlist-eval svex-apply)
           (svex-env-lookup 4vec-part-select 4vec-concat))
     :do-not-induct t))))

(local
 (defthmd s14-scratch-evaluation-and-public-native-base-have-identical-state
   (equal (s14-snapshot-state-env prior rst rx) (s14-public-native-base rst rx prior))
   :hints (("Goal"
     :in-theory (union-theories '(s14-snapshot-state-env s14-public-native-base
                s14-public-base-env) (theory 'minimal-theory))))))

(defthmd s14-physical-scratch-address-counters-are-the-current-cursor-coordinates
  (let ((view (m5d-vg-cursor-view prior)))
    (equal (s14-scratch-board-coordinate prior rx)
           (list (nth 2 view) (nth 4 view) (nth 5 view) (nth 6 view)
                 (nth 7 view) (nth 8 view))))
  :hints (("Goal"
    :use ((:instance m5d-vg-view-reads-the-actual-prior-registers (rst 1))
          (:instance s14-scratch-live-counter-is-the-corresponding-cursor-delay-term
            (label "pc") (name '("core" . "pc")) (width 8)
            (env (s14-public-native-base 1 rx prior)))
          (:instance s14-scratch-live-counter-is-the-corresponding-cursor-delay-term
            (label "ii") (name '("core" . "weight_ii")) (width 9)
            (env (s14-public-native-base 1 rx prior)))
          (:instance s14-scratch-live-counter-is-the-corresponding-cursor-delay-term
            (label "jj") (name '("core" . "weight_jj")) (width 8)
            (env (s14-public-native-base 1 rx prior)))
          (:instance s14-scratch-live-counter-is-the-corresponding-cursor-delay-term
            (label "kk") (name '("core" . "kk")) (width 3)
            (env (s14-public-native-base 1 rx prior)))
          (:instance s14-scratch-live-counter-is-the-corresponding-cursor-delay-term
            (label "ell") (name '("core" . "ell")) (width 3)
            (env (s14-public-native-base 1 rx prior)))
          (:instance s14-scratch-live-counter-is-the-corresponding-cursor-delay-term
            (label "pos") (name "tape_addr") (width 7)
            (env (s14-public-native-base 1 rx prior))))
    :in-theory (union-theories '(s14-scratch-board-coordinate
         s14-scratch-native-counter-values s14-scratch-evaluation-and-public-native-base-have-identical-state
         m5d-vg-cursor-view s14-public-read-fields svexlist-eval-of-cons svexlist-eval-when-atom-cheap
         (:e s14-scratch-native-low-word) (:e s14-public-previous-term)
         nth (:e natp) (:e member-equal) (:e nth) (:e zp) (:e binary-+) (:e svexlist-eval)
         (:e endp) (:e strip-cdrs) (:e s14-scratch-native-index-terms)
         (:e car) (:e cdr) car-cons cdr-cons cons-equal)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-legal-released-service-types-all-physical-scratch-address-counters
  (implies (s14-native-legal-control-statep prior)
    (svex-env-boolmasks-ok (s14-snapshot-state-env prior 1 rx) (s14-scratch-native-types)))
  :hints (("Goal"
    :use ((:instance m5ds-covered-native-mask-follows-from-the-old-service-state
             (need (s14-scratch-native-types))))
    :in-theory (union-theories '(s14-scratch-evaluation-and-public-native-base-have-identical-state
           (:e s14-scratch-native-types) (:e m5ds-masks-covered) (:e svar-boolmasks-p))
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
