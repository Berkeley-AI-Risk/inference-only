(in-package "SV")
(include-book "native-owner-prior" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))

(local
 (make-event
  (b* ((length (s14-public-control-word '("length" "length" 8) :old))
       (low (s14-public-control-word '("cached" "cached" 7) :old))
       (lc (s14-public-unsigned-check 8 length))
       (cc (s14-public-unsigned-check 7 low))
       (lp (s14-public-proof-for-difference (s14-public-bit-difference lc -1)
                                            *s14-fitted-completion-inputs*))
       (cp (s14-public-proof-for-difference (s14-public-bit-difference cc -1)
                                            *s14-fitted-completion-inputs*)))
    (value
     `(defthmd s14-old-physical-context-words-are-bounded
        (implies (svex-env-boolmasks-ok env *s14-fitted-completion-inputs*)
          (and (unsigned-byte-p 8 (s14-physical-owner-field :length env))
               (unsigned-byte-p 7 (s14-physical-owner-field :cached env))))
        :hints (("Goal"
          :use ((:instance s14-public-verified-outputs-agree
                  (lhs ',lc) (rhs -1) (masks *s14-fitted-completion-inputs*) (proof ',lp))
                (:instance s14-public-verified-outputs-agree
                  (lhs ',cc) (rhs -1) (masks *s14-fitted-completion-inputs*) (proof ',cp))
                (:instance s14-public-symbolic-unsigned-check-is-the-integer-type (w 8) (term ',length))
                (:instance s14-public-symbolic-unsigned-check-is-the-integer-type (w 7) (term ',low)))
          :in-theory (union-theories '(s14-physical-owner-field svex-eval-of-quoted
                  (:e s14-public-mode-location) (:e s14-public-control-word)
                  (:e s14-public-unsigned-check) (:e member-equal) (:e svex-kind)
                  (:e natp) (:e svex-quote->val) (:e s14-snapshot-verified-proof)
                  (:e s14-public-bit-difference) (:e svar-boolmasks-p) (:e cdr))
               (theory 'minimal-theory))
          :do-not '(preprocess) :do-not-induct t)))))))

(defthmd s14-actual-owner-registers-determine-the-source-prior-mode
  (implies (s14-fitted-owner-inputs-known prior rst rx)
    (equal (s14-fitted-owner-prior-mode prior rst rx)
           (s14-fitted-public-mode prior)))
  :hints (("Goal"
    :use (s14-physical-old-owner-mode-is-the-mode-used-by-the-source-row
          (:instance s14-old-physical-context-words-are-bounded
             (env (s14-public-native-base rst rx prior))))
    :in-theory (union-theories '(s14-fitted-owner-inputs-known) (theory 'minimal-theory))
    :do-not-induct t)))

(local
 (defthm s14-native-packed-owner-word-is-an-integer
   (integerp (s14-public-word-from-mode-env fields env))
   :rule-classes :type-prescription
   :hints (("Goal" :induct (s14-public-word-from-mode-env fields env)
            :in-theory (enable s14-public-word-from-mode-env)))))

(local
 (defthmd s14-actual-packed-mode-row-satisfies-the-original-owner-rules
   (let* ((s (s14-fitted-owner-prior-mode prior rst rx))
          (cut (s14-public-mode-inputs (s14-public-native-base rst rx prior)))
          (word (s14-public-control-word-from-env cut))
          (row (s14-fitted-owner-row prior rst rx)))
     (implies (s14-mode-valid s) (s14-mode-checks s word row)))
   :hints (("Goal"
    :use ((:instance s14-connected-service-modes-one-clock
           (busy (car (s14-fitted-owner-prior-mode prior rst rx)))
           (sending (cadr (s14-fitted-owner-prior-mode prior rst rx)))
           (length (caddr (s14-fitted-owner-prior-mode prior rst rx)))
           (cached (cadddr (s14-fitted-owner-prior-mode prior rst rx)))
           (word (s14-public-control-word-from-env
                   (s14-public-mode-inputs (s14-public-native-base rst rx prior))))))
    :in-theory (union-theories '(s14-fitted-owner-prior-mode s14-public-mode-state-from-env
         s14-public-vals-by-name s14-fitted-owner-row s14-public-packed-mode-row
         s14-public-control-word-from-env (:type-prescription s14-native-packed-owner-word-is-an-integer)
         car-cons cdr-cons (:e endp) (:e car) (:e cdr))
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-actual-fitted-owner-mode-preserves-legality
  (implies (and (bitp rst) (bitp rx) (s14-fitted-owner-inputs-known prior rst rx)
                (s14-mode-valid (s14-fitted-public-mode prior)))
           (s14-mode-valid (s14-fitted-public-mode (s14-public-native-high prior rst rx))))
  :hints (("Goal"
    :use (s14-actual-owner-registers-determine-the-source-prior-mode
          s14-native-rising-edge-advances-all-four-owner-mode-registers
          s14-actual-packed-mode-row-satisfies-the-original-owner-rules
          (:instance s14-mode-checks-preserve
             (s (s14-fitted-owner-prior-mode prior rst rx))
             (word (s14-public-control-word-from-env
                   (s14-public-mode-inputs (s14-public-native-base rst rx prior))))
             (row (s14-fitted-owner-row prior rst rx))))
    :in-theory (theory 'minimal-theory) :do-not '(preprocess) :do-not-induct t)))
