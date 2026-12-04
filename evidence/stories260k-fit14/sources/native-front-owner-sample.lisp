(in-package "SV")
(include-book "native-front-step" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-public-mode-clock" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-public-mode-successor" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(local
 (defthmd s14-packet-control-state-agrees-with-the-old-mode-state
    (let* ((env (s14-public-native-base rst rx prior))
           (source (s14-native-parser-source-inputs env))
           (sample (s14-native-front-sample rst rx source))
           (mode (s14-fitted-owner-prior-mode prior rst rx)))
      (and (equal (nth 3 sample) (car mode))
           (equal (nth 2 sample) (cadr mode))
           (equal (nth 5 sample) (caddr mode))))
   :hints (("Goal" :in-theory
     (union-theories '(s14-native-parser-source-inputs s14-native-front-sample
           s14-fitted-owner-prior-mode s14-public-mode-inputs
           s14-public-mode-state-from-env s14-public-vals-by-name
           svex-env-lookup-of-svex-alist-eval (:e s14-public-parser-sources)
           (:e s14-public-packed-mode-sources) (:e svex-lookup)
           (:e nth) nth (:e zp) (:e binary-+) (:e endp)
           (:e car) (:e cdr) car-cons cdr-cons)
        (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-packet-control-samples-the-native-completion-equation
   (let* ((base (s14-public-native-base rst rx prior))
          (sample (s14-native-front-sample rst rx (s14-native-parser-source-inputs base))))
      (equal (nth 4 sample) (svex-eval (cadr (s14-public-front-pair :done)) base)))
   :hints (("Goal" :in-theory
     (union-theories '(s14-native-parser-source-inputs s14-native-front-sample
          svex-env-lookup-of-svex-alist-eval (:e s14-public-parser-sources)
          (:e s14-public-front-pair) (:e svex-lookup) (:e nth) nth (:e zp)
          (:e binary-+) (:e car) (:e cdr) car-cons cdr-cons)
        (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-packet-control-samples-the-actual-completion-contact
   (implies (s14-fitted-owner-inputs-known prior rst rx)
      (let* ((base (s14-public-native-base rst rx prior))
             (source (s14-native-parser-source-inputs base))
             (sample (s14-native-front-sample rst rx source)))
        (equal (nth 4 sample)
               (svex-env-lookup "chip/service/done_Z" (s14-public-native-pre prior rst rx)))))
   :hints (("Goal"
     :use (s14-packet-control-samples-the-native-completion-equation
          (:instance s14-public-native-preedge-snapshot-is-driven-by-the-fitted-equation
                     (wire "chip/service/done_Z"))
          (:instance s14-sampled-done-contact-is-the-core-completion
                     (env (s14-public-native-base rst rx prior))))
     :in-theory (union-theories '(s14-fitted-owner-inputs-known
         (:e s14-public-front-pair) (:e s14-public-pre-contact)
         (:e s14-machine-tables) (:e svex-lookup) (:e car) (:e cdr) car-cons cdr-cons)
       (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (fgl::def-fgl-thm s14-legal-owner-clock-has-one-bit-completion
   (let ((mode (list busy sending length cached)))
     (implies (and (s14-mode-valid mode) (integerp word))
       (bitp (nth 9 (s14-mode-row mode word)))))
   :rule-classes nil))

(local
 (defthm s14-packed-frontend-control-helper-always-returns-an-integer
   (integerp (s14-public-word-from-mode-env fields env))
   :rule-classes :type-prescription
   :hints (("Goal" :induct (s14-public-word-from-mode-env fields env)
            :in-theory (enable s14-public-word-from-mode-env)))))

(local
 (defthmd s14-source-mode-row-completion-is-one-bit
   (implies (and (s14-mode-valid mode)
                 (equal mode (list (car mode) (cadr mode) (caddr mode) (cadddr mode))))
     (bitp (nth 9 (s14-mode-row mode (s14-public-control-word-from-env env)))))
   :hints (("Goal"
     :use ((:instance s14-legal-owner-clock-has-one-bit-completion
             (busy (car mode)) (sending (cadr mode))
             (length (caddr mode)) (cached (cadddr mode))
             (word (s14-public-control-word-from-env env))))
     :in-theory (union-theories '(s14-mode-valid s14-public-control-word-from-env
             (:type-prescription s14-packed-frontend-control-helper-always-returns-an-integer)
             car-cons cdr-cons)
         (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-mode-row-at-the-actual-physical-cut-has-binary-completion
   (implies (s14-mode-valid (s14-fitted-owner-prior-mode prior rst rx))
     (bitp (nth 9 (s14-fitted-owner-row prior rst rx))))
   :hints (("Goal"
     :use ((:instance s14-source-mode-row-completion-is-one-bit
              (mode (s14-fitted-owner-prior-mode prior rst rx))
              (env (s14-public-mode-inputs (s14-public-native-base rst rx prior)))))
     :in-theory (union-theories '(s14-fitted-owner-prior-mode s14-fitted-owner-row
           s14-public-packed-mode-row s14-public-mode-state-from-env s14-public-vals-by-name
           (:e endp) (:e car) (:e cdr) car-cons cdr-cons)
         (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-native-owner-state-types-the-actual-frontend-sample
   (let* ((base (s14-public-native-base rst rx prior))
          (sample (s14-native-front-sample rst rx (s14-native-parser-source-inputs base))))
     (implies (and (bitp rst) (bitp rx) (s14-fitted-owner-inputs-known prior rst rx)
                   (s14-mode-valid (s14-fitted-owner-prior-mode prior rst rx)))
              (s14-control-samplep sample)))
   :hints (("Goal"
     :use (s14-packet-control-state-agrees-with-the-old-mode-state
           s14-packet-control-samples-the-actual-completion-contact
           s14-real-clock-done-matches-packed-ownership
           s14-mode-row-at-the-actual-physical-cut-has-binary-completion)
     :in-theory (union-theories '(s14-native-front-sample s14-mode-valid s14-control-samplep
            bitp unsigned-byte-p integer-range-p nth (:e nth) (:e zp) (:e binary-+)
            (:e expt) (:e <) (:e equal)
            (:e car) (:e cdr) car-cons cdr-cons)
           (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t)))
