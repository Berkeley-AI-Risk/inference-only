(in-package "SV")
(include-book "native-exp-rom-physical-edge" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))

(defun s14-exp-cut-lane-variables (lane)
  (list "sampled-exp-address" (s14-fitted-exp-image-key lane)))

(local
 (defthmd s14-each-lookup-cut-uses-only-address-and-its-own-image
  (implies (and (natp lane) (< lane 8))
    (b* ((x (nth lane *s14-fitted-exp-lookup-forms*))
         (keys (s14-exp-cut-lane-variables lane))
         (image (cadr keys)))
      (and (subsetp-equal (svex-vars x) (svarlist-fix keys))
           (svar-p image)
           (not (member-equal image '("core_clk" "service_rst_n" "uart_rx_d" "sampled-exp-address")))
           (svex-env-boundp image (cadddr (s14-machine-tables))))))
  :hints (("Goal"
    :cases ((equal lane 0) (equal lane 1) (equal lane 2) (equal lane 3)
            (equal lane 4) (equal lane 5) (equal lane 6) (equal lane 7))
    :in-theory (union-theories '(natp (:e nth) (:e member-equal) (:e svar-p)
            (:e s14-exp-cut-lane-variables) (:e svex-vars) (:e svarlist-fix)
            (:e subsetp-equal) (:e svex-env-boundp) (:e s14-machine-tables)
            (:e car) (:e cdr) car-cons cdr-cons)
        (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-address-and-image-extract-has-two-lookup-values
  (equal (svex-env-extract (list "sampled-exp-address" image) env)
         (list (cons "sampled-exp-address" (svex-env-lookup "sampled-exp-address" env))
               (cons (svar-fix image) (svex-env-lookup image env))))
  :hints (("Goal" :in-theory (enable svex-env-extract svex-env-fastlookup)))))

(local
 (defthmd s14-exp-image-lookup-of-a-pin-binding
  (equal (svex-env-lookup key (cons (cons pin value) rest))
         (if (equal (svar-fix key) pin) (4vec-fix value) (svex-env-lookup key rest)))
  :hints (("Goal" :in-theory (enable svex-env-lookup)))))

(local
 (defthmd s14-the-two-lookup-environments-agree-on-the-address-and-the-rom-image
   (let ((addr (s14-exp-native-sampled-address prior rst rx))
         (keys (s14-exp-cut-lane-variables lane)))
     (implies (and (natp lane) (< lane 8))
       (equal (svex-env-extract keys
                  (acons "sampled-exp-address" addr (s14-native-exp-low-parameter-environment rst rx prior)))
              (svex-env-extract keys (s14-exp-board-lookup-environment addr)))))
  :hints (("Goal"
     :use (s14-each-lookup-cut-uses-only-address-and-its-own-image)
     :in-theory (union-theories '(s14-address-and-image-extract-has-two-lookup-values
                 s14-exp-cut-lane-variables s14-native-exp-low-parameter-environment
                 s14-exp-board-lookup-environment s14-public-native-base s14-public-base-env
                 s14-exp-image-lookup-of-a-pin-binding svex-env-lookup-of-append
                 svar-fix-when-svar-p (:e svar-fix) (:e svar-p) acons car-cons cdr-cons
                 member-equal (:e member-equal))
                (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-physical-exponential-cut-selects-the-same-immutable-rom-lane
  (implies (and (natp lane) (< lane 8))
    (equal (s14-exp-native-cut-lane-eval lane prior rst rx)
      (svex-eval (nth lane *s14-fitted-exp-lookup-forms*)
         (s14-exp-board-lookup-environment (s14-exp-native-sampled-address prior rst rx)))))
  :hints (("Goal"
     :use (s14-each-lookup-cut-uses-only-address-and-its-own-image
           s14-the-two-lookup-environments-agree-on-the-address-and-the-rom-image
           (:instance svex-eval-extract-var-superset
              (x (nth lane *s14-fitted-exp-lookup-forms*)) (vars (s14-exp-cut-lane-variables lane))
              (env (acons "sampled-exp-address" (s14-exp-native-sampled-address prior rst rx)
                                               (s14-native-exp-low-parameter-environment rst rx prior))))
           (:instance svex-eval-extract-var-superset
              (x (nth lane *s14-fitted-exp-lookup-forms*)) (vars (s14-exp-cut-lane-variables lane))
              (env (s14-exp-board-lookup-environment (s14-exp-native-sampled-address prior rst rx)))))
     :in-theory (union-theories '(s14-exp-native-cut-lane-eval) (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t)))
