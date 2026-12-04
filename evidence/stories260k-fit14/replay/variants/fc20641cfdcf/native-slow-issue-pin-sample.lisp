(in-package "SV")

(include-book "native-fetch-observer-pins" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-fast-register-clock" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "payload-observer" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "snapshot-sampled-mask" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))

(defun s14-slow-issue-snapshot (postp prior rx)
  (if postp (s14-public-native-post prior 1 rx)
    (s14-public-native-pre prior 1 rx)))

(defun s14-slow-issue-one-pin (wire postp)
  (if (bitp wire) wire
    (s14-snapshot-code-bit
      (if postp (s14-fetch-actual-post-form wire)
        (s14-public-pre-contact wire)))))

(defun s14-slow-issue-pin-vector (wires postp)
  (if (endp wires) 0
    (svex-call 'concat (list 1 (s14-slow-issue-one-pin (car wires) postp)
                               (s14-slow-issue-pin-vector (cdr wires) postp)))))

(defun s14-slow-issue-pin-listed-p (wire postp)
  (or (bitp wire)
      (and (stringp wire)
           (svex-lookup wire (if postp (caddr (s14-machine-tables))
                                 (cadr (s14-machine-tables)))))))

(defun s14-slow-issue-pins-listed (wires postp)
  (if (endp wires) t
    (and (s14-slow-issue-pin-listed-p (car wires) postp)
         (s14-slow-issue-pins-listed (cdr wires) postp))))

(defund s14-slow-issue-contact-term (name postp)
  (s14-slow-issue-pin-vector (s14-fast-formal-names name) postp))

(local
 (defthmd s14-slow-issue-raw-contact-reflects-the-probe-bit
   (implies (and (stringp wire) (svex-env-p snapshot))
     (equal (s14-snapshot-observation-bit (svex-env-lookup wire snapshot))
            (s14-snapshot-observation-bit (s14-probe-bit wire snapshot))))
   :hints (("Goal" :cases ((hons-assoc-equal wire snapshot))
     :in-theory (enable s14-probe-bit s14-snapshot-observation-bit
                        svex-env-lookup svar-fix hons-get bitp)))))

(defthmd s14-slow-issue-eval-integer
  (implies (integerp literal) (equal (svex-eval literal env) literal))
  :hints (("Goal" :in-theory (enable svex-eval svex-kind svex-quote->val 4vec-fix 4vec-p))))

(local
 (defthmd s14-slow-issue-one-compiled-pin-reflects-the-snapshot-bit
   (implies (and (bitp rx) (s14-slow-issue-pin-listed-p wire postp))
     (equal (svex-eval (s14-slow-issue-one-pin wire postp)
                       (s14-public-native-base 1 rx prior))
            (s14-snapshot-observation-bit
              (s14-probe-bit wire (s14-slow-issue-snapshot postp prior rx)))))
   :hints (("Goal"
     :cases (postp (bitp wire))
     :use (s14-fetch-before-and-after-are-native-contact-environments
           s14-fetch-post-snapshot-uses-the-compiled-edge
           (:instance s14-public-native-preedge-snapshot-is-driven-by-the-fitted-equation (rst 1))
           (:instance s14-slow-issue-raw-contact-reflects-the-probe-bit
                      (snapshot (s14-public-native-pre prior 1 rx)))
           (:instance s14-slow-issue-raw-contact-reflects-the-probe-bit
                      (snapshot (s14-public-native-post prior 1 rx))))
     :in-theory (union-theories '(s14-slow-issue-one-pin s14-slow-issue-pin-listed-p s14-slow-issue-snapshot
                   s14-snapshot-code-bit-reflects-knownness s14-slow-issue-eval-integer
                   s14-probe-bit s14-snapshot-observation-bit bitp (:e bitp)
                   (:e equal) (:e consp) (:e integerp))
                (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-slow-issue-concat-one-pin-and-tail
   (equal (svex-eval (svex-call 'concat (list 1 bit tail)) env)
          (4vec-concat 1 (svex-eval bit env) (svex-eval tail env)))
   :hints (("Goal" :in-theory (enable svex-eval svexlist-eval svex-apply)))))

(local
 (defthmd s14-slow-issue-classify-leading-bit-and-tail
   (implies (4vec-p tail)
     (equal (s14-snapshot-classify-strobes
              (4vec-concat 1 (s14-snapshot-observation-bit bit) tail))
            (if (and (bitp bit) (natp (s14-snapshot-classify-strobes tail)))
                (+ bit (* 2 (s14-snapshot-classify-strobes tail))) :unobserved)))
   :hints (("Goal" :cases ((equal bit 0) (equal bit 1))
     :in-theory (enable s14-snapshot-classify-strobes s14-snapshot-observation-bit
                        bitp bitops::ash-is-expt-*-x logapp acl2::expt2
                        4vec-concat 4vec->upper 4vec->lower 4vec 2vec-p 4vec-p 2vec natp)))))

(local
 (defthmd s14-slow-issue-compiled-pins-reflect-the-observed-word
   (implies (and (bitp rx) (s14-slow-issue-pins-listed wires postp))
     (equal (s14-snapshot-classify-strobes
              (svex-eval (s14-slow-issue-pin-vector wires postp)
                         (s14-public-native-base 1 rx prior)))
            (s14-probe-word wires (s14-slow-issue-snapshot postp prior rx))))
   :hints (("Goal" :induct (s14-slow-issue-pin-vector wires postp)
     :in-theory (union-theories '(s14-slow-issue-pin-vector s14-slow-issue-pins-listed
                   s14-slow-issue-one-compiled-pin-reflects-the-snapshot-bit
                   s14-slow-issue-concat-one-pin-and-tail s14-slow-issue-classify-leading-bit-and-tail
                   return-type-of-svex-eval.val s14-probe-word svex-eval-of-quoted
                   (:e svex-kind) (:e svex-quote->val) (:e s14-snapshot-classify-strobes)
                   (:e natp) car-cons cdr-cons)
                (theory 'minimal-theory))))))

(defthmd s14-slow-issue-observed-word-is-its-compiled-contact-sample
  (implies (and (bitp rx) (assoc-equal name acl2::*s14-physical-issue-pins*)
                (s14-slow-issue-pins-listed (s14-fast-formal-names name) postp))
    (equal (s14-issued-connected-word name (s14-slow-issue-snapshot postp prior rx))
           (s14-snapshot-classify-strobes
             (svex-eval (s14-slow-issue-contact-term name postp)
                        (s14-public-native-base 1 rx prior)))))
  :hints (("Goal"
    :use ((:instance s14-slow-issue-compiled-pins-reflect-the-observed-word
                      (wires (s14-fast-formal-names name))))
    :in-theory (union-theories '(s14-slow-issue-contact-term
                   s14-issued-connected-word s14-fast-formal-names)
                (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
