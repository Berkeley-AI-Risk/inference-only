(in-package "SV")
(include-book "native-public-mode-clock" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))
(defund s14-fitted-owner-prior-mode (prior rst rx)
 (s14-public-mode-state-from-env (s14-public-mode-inputs (s14-public-native-base rst rx prior))))
(local (defthmd s14-packed-mode-has-four-entries
 (equal (list (car (s14-public-mode-state-from-env env)) (cadr (s14-public-mode-state-from-env env))
             (caddr (s14-public-mode-state-from-env env)) (cadddr (s14-public-mode-state-from-env env)))
        (s14-public-mode-state-from-env env))
 :hints (("Goal" :in-theory (union-theories '(s14-public-mode-state-from-env s14-public-vals-by-name
     (:e endp) (:e car) (:e cdr) car-cons cdr-cons) (theory 'minimal-theory)) :do-not-induct t))))
(local (defthm s14-all-owner-words-are-integers
 (integerp (s14-public-word-from-mode-env fields env))
 :rule-classes :type-prescription
 :hints (("Goal" :induct (s14-public-word-from-mode-env fields env) :in-theory (enable s14-public-word-from-mode-env)))))
(local (defthmd s14-any-source-owner-control-word-is-integer
 (integerp (s14-public-control-word-from-env env))
 :hints (("Goal" :in-theory (enable s14-public-control-word-from-env)))))
(local (defthmd s14-row-cache-value-fits-byte
 (implies (s14-mode-valid (list a b c d)) (unsigned-byte-p 8 d))
 :hints (("Goal" :in-theory (enable s14-mode-valid) :do-not-induct t))))
(local (defthmd s14-mode-row-cache-is-well-formed
 (implies (and (s14-mode-valid (s14-public-mode-state-from-env env)))
   (b* ((s (s14-public-mode-state-from-env env)) (word (s14-public-control-word-from-env env))
        (row (s14-mode-row s word)))
    (and (unsigned-byte-p 8 (cadddr row))
         (equal (s14-public-cache-view (caddr row) (loghead 7 (cadddr row))) (cadddr row)))))
 :hints (("Goal" :use (s14-packed-mode-has-four-entries s14-any-source-owner-control-word-is-integer
     (:instance s14-cache-view-is-the-whole-successor-of-a-legal-service-edge
      (busy (car (s14-public-mode-state-from-env env))) (sending (cadr (s14-public-mode-state-from-env env)))
      (length (caddr (s14-public-mode-state-from-env env))) (cached (cadddr (s14-public-mode-state-from-env env)))
      (word (s14-public-control-word-from-env env)))
     (:instance s14-connected-service-modes-one-clock
      (busy (car (s14-public-mode-state-from-env env))) (sending (cadr (s14-public-mode-state-from-env env)))
      (length (caddr (s14-public-mode-state-from-env env))) (cached (cadddr (s14-public-mode-state-from-env env)))
      (word (s14-public-control-word-from-env env)))
     (:instance s14-mode-checks-preserve (s (s14-public-mode-state-from-env env))
      (word (s14-public-control-word-from-env env))
      (row (s14-mode-row (s14-public-mode-state-from-env env) (s14-public-control-word-from-env env))))
     (:instance s14-row-cache-value-fits-byte
      (a (car (s14-mode-row (s14-public-mode-state-from-env env) (s14-public-control-word-from-env env))))
      (b (cadr (s14-mode-row (s14-public-mode-state-from-env env) (s14-public-control-word-from-env env))))
      (c (caddr (s14-mode-row (s14-public-mode-state-from-env env) (s14-public-control-word-from-env env))))
      (d (cadddr (s14-mode-row (s14-public-mode-state-from-env env) (s14-public-control-word-from-env env))))))
     :in-theory (theory 'minimal-theory) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd s14-cache-low-seven-of-unsigned
 (implies (unsigned-byte-p 8 x) (equal (4vec-concat 7 x 0) (loghead 7 x)))
 :hints (("Goal" :in-theory (enable 4vec-concat 4vec->upper 4vec->lower 2vec-p 2vec->val 4vec-zero-ext unsigned-byte-p) :do-not-induct t))))
(local (defthmd s14-owner-row-first-four-are-their-own-fields
 (and (equal (nth 0 x) (car x)) (equal (nth 1 x) (cadr x))
      (equal (nth 2 x) (caddr x)) (equal (nth 3 x) (cadddr x)))
 :hints (("Goal" :in-theory (enable nth) :do-not-induct t))))
(defthmd s14-native-rising-edge-advances-all-four-owner-mode-registers
 (let* ((s (s14-fitted-owner-prior-mode prior rst rx)) (row (s14-fitted-owner-row prior rst rx)))
   (implies (and (bitp rst) (bitp rx) (s14-fitted-owner-inputs-known prior rst rx) (s14-mode-valid s))
    (equal (s14-fitted-public-mode (s14-public-native-high prior rst rx))
           (list (car row) (cadr row) (caddr row) (cadddr row)))))
 :hints (("Goal" :use (s14-real-clock-busy-matches-packed-ownership s14-real-clock-sending-matches-packed-ownership
     s14-real-clock-length-matches-packed-ownership s14-real-clock-cached-matches-packed-ownership
     (:instance s14-mode-row-cache-is-well-formed (env (s14-public-mode-inputs (s14-public-native-base rst rx prior)))))
   :in-theory (union-theories '(s14-fitted-public-mode s14-fitted-owner-prior-mode s14-fitted-owner-row
      s14-public-packed-mode-row s14-cache-low-seven-of-unsigned s14-owner-row-first-four-are-their-own-fields)
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
