(in-package "SV")

(include-book "native-intake-ordinary-q" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(defund s14-intake-i-prior-term ()
  (s14-public-previous-term (nth 4 *m5d-vg-cursor-fields*)))

(local (assert-event
  (equal (s14-arithmetic-source-word "i") (svex-rewrite-top (s14-intake-i-prior-term)))))

(local (defthmd s14-intake-i-term-is-the-cursor-field
  (equal (svex-eval (s14-intake-i-prior-term) env)
         (nth 4 (m5d-vg-cursor-view env)))
  :hints (("Goal"
           :in-theory (union-theories '(s14-intake-i-prior-term m5d-vg-cursor-view
                                       s14-public-read-fields nth (:e nth) (:e zp)
                                       (:e binary-+) (:e endp) car-cons cdr-cons)
                                     (theory 'minimal-theory))
           :do-not-induct t))))

(defthmd s14-intake-i-is-the-original-age-two-coordinate
  (let ((env (s14-public-native-base 1 rx prior))
        (i (nth 4 (m5d-vg-cursor-view prior))))
    (implies (unsigned-byte-p 9 i)
             (equal (s14-fast-source-word "i" (s14-fast-age-two-payload env)) i)))
  :hints (("Goal"
           :use ((:instance s14-intake-packed-source-field-is-the-fitted-contact
                            (field "i") (env (s14-public-native-base 1 rx prior)))
                 (:instance m5d-vg-view-reads-the-actual-prior-registers (rst 1))
                 (:instance s14-intake-i-term-is-the-cursor-field
                            (env (s14-public-native-base 1 rx prior)))
                 (:instance svex-rewrite-top-correct (x (s14-intake-i-prior-term))
                            (env (s14-public-native-base 1 rx prior))))
           :in-theory (union-theories '(acl2::loghead-identity ifix unsigned-byte-p integer-range-p
                                       (:e s14-delivery-packed-field-layout) (:e assoc-equal)
                                       (:e s14-arithmetic-source-word) (:e s14-intake-i-prior-term)
                                       (:e svex-rewrite-top) (:e car) (:e cdr) (:e equal))
                                     (theory 'minimal-theory))
           :do-not-induct t)))

(defthmd s14-intake-immediate-role-reads-original-literal-or-loop-index
  (let* ((env (s14-public-native-base 1 rx prior))
         (i (nth 4 (m5d-vg-cursor-view prior)))
         (locals (s14-entry-locals i j k ell pos)))
    (implies (and (unsigned-byte-p 9 i)
                  (or (signed-byte-p 64 arg) (eq arg 'acl2::i)))
             (equal (s14-fast-role-value (s14-delivery-role arg) (s14-fast-age-two-payload env))
                    (acl2::tp-index arg locals))))
  :hints (("Goal"
           :cases ((eq arg 'acl2::i))
           :use (s14-intake-i-is-the-original-age-two-coordinate
                 (:instance s14-matched-source-wire-delivers-the-untruncated-logical-word
                            (pins (list (cons "ii" (nth 4 (m5d-vg-cursor-view prior)))))
                            (locals (s14-entry-locals (nth 4 (m5d-vg-cursor-view prior)) j k ell pos))))
           :in-theory (e/d (s14-delivery-role s14-role-name s14-fast-role-value s14-port-carries-source-p
                            s14-source-value s14-entry-locals acl2::tp-index acl2::tp-get
                            svex-env-lookup 4vec-fix acl2::loghead-identity)
                           (s14-fast-source-word s14-fast-age-two-payload s14-operand-expression
                            s14-public-native-base m5d-vg-cursor-view svex-eval loghead logext))
           :do-not-induct t)))
