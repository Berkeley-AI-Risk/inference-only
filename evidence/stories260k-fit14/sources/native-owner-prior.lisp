(in-package "SV")
(include-book "native-public-mode-successor" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(local
 (defthmd s14-old-mode-field-is-its-register-slice
   (implies (member-equal width '(1 7 8))
     (equal (svex-eval (s14-public-control-word (list name path width) :old) env)
            (4vec-concat width (svex-env-lookup (s14-public-register-key path) env) 0)))
   :hints (("Goal" :in-theory (e/d (s14-public-control-word s14-public-limit-term
                    svex-eval svexlist-eval svex-apply)
                    (svex-env-lookup 4vec-concat))
            :do-not-induct t))))

(local
 (defthm s14-mode-old-register-lookup-of-binding
   (equal (svex-env-lookup key (cons (cons name word) env))
          (if (and (svar-p name) (equal (svar-fix key) name))
              (4vec-fix word)
            (svex-env-lookup key env)))
   :hints (("Goal" :in-theory (enable svex-env-lookup svex-env-fix)))))

(local
 (defthmd s14-pins-and-params-do-not-change-the-physical-prior-mode
   (equal (s14-fitted-public-mode (s14-public-native-base rst rx prior))
          (s14-fitted-public-mode prior))
   :hints (("Goal" :in-theory
      (union-theories '(s14-fitted-public-mode s14-physical-owner-field
            s14-old-mode-field-is-its-register-slice
            s14-public-native-base s14-public-base-env
            (:e s14-public-mode-location) (:e s14-public-register-key)
            s14-mode-old-register-lookup-of-binding svex-env-lookup-of-append
            (:e svar-fix) (:e svar-p) (:e equal) (:e member-equal) member-equal
            (:e s14-machine-tables) (:e svex-env-boundp)
            (:e car) (:e cdr) car-cons cdr-cons)
        (theory 'minimal-theory)) :do-not-induct t))))

(local
 (fgl::def-fgl-thm s14-known-cache-packing-is-the-physical-length-reconstruction
    (implies (and (unsigned-byte-p 8 length) (unsigned-byte-p 7 low))
      (equal (4vec-bitor low (4vec-bitand 128 (4vec-== length 129)))
             (s14-public-cache-view length low)))
    :rule-classes nil))

(local
 (defthmd s14-evaluate-cache-source-with-two-arbitrary-terms
   (equal (svex-eval
            (svex-call 'bitor (list low (svex-call 'bitand (list 128 (svex-call '== (list length 129))))))
            env)
          (4vec-bitor (svex-eval low env)
             (4vec-bitand 128 (4vec-== (svex-eval length env) 129))))
   :hints (("Goal" :in-theory (enable svex-eval svexlist-eval svex-apply)
            :do-not-induct t))))

(local
 (defthmd s14-fitted-source-mode-is-the-physical-view-with-known-length-and-cache
   (let* ((length (s14-physical-owner-field :length env))
          (low (s14-physical-owner-field :cached env)))
     (implies (and (unsigned-byte-p 8 length) (unsigned-byte-p 7 low))
        (equal (s14-public-mode-state-from-env (s14-public-mode-inputs env))
               (s14-fitted-public-mode env))))
   :hints (("Goal" :use ((:instance s14-evaluate-cache-source-with-two-arbitrary-terms
                          (low (s14-public-control-word '("cached" "cached" 7) :old))
                          (length (s14-public-control-word '("length" "length" 8) :old)))
                         (:instance s14-known-cache-packing-is-the-physical-length-reconstruction
                          (length (s14-physical-owner-field :length env))
                          (low (s14-physical-owner-field :cached env))))
            :in-theory
             (union-theories '(s14-fitted-public-mode s14-physical-owner-field
                 s14-public-mode-inputs s14-public-mode-state-from-env s14-public-vals-by-name
                 svex-env-lookup-of-svex-alist-eval (:e s14-public-packed-mode-sources)
                 (:e s14-public-mode-location) (:e s14-public-control-word) (:e svex-lookup)
                 (:e svex-call) (:e endp) (:e car) (:e cdr) car-cons cdr-cons)
                (theory 'minimal-theory))
            :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-physical-old-owner-mode-is-the-mode-used-by-the-source-row
   (let ((base (s14-public-native-base rst rx prior)))
     (implies (and (unsigned-byte-p 8 (s14-physical-owner-field :length base))
                   (unsigned-byte-p 7 (s14-physical-owner-field :cached base)))
         (equal (s14-fitted-owner-prior-mode prior rst rx)
                (s14-fitted-public-mode prior))))
   :hints (("Goal" :use ((:instance s14-fitted-source-mode-is-the-physical-view-with-known-length-and-cache
                                   (env (s14-public-native-base rst rx prior)))
                          s14-pins-and-params-do-not-change-the-physical-prior-mode)
             :in-theory (union-theories '(s14-fitted-owner-prior-mode) (theory 'minimal-theory))
             :do-not-induct t)))
