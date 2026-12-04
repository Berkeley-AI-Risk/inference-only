(in-package "SV")

(include-book "native-fetch-rotary-cone" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))

(defun s14-fetch-rotary-at-one-of-the-sites (term sites)
  (if (endp sites) 0
    (svex-call 'bitor
               (list (m5d-vg-test '=== term (car sites))
                     (s14-fetch-rotary-at-one-of-the-sites term (cdr sites))))))

(defun s14-fetch-rotary-cursor-addr-terms ()
  (let* ((old (m5d-vg-prior-terms *m5d-vg-cursor-fields*))
         (pc (nth 2 old))
         (age (nth 3 old))
         (i (nth 4 old))
         (pos (nth 8 old))
         (enabled (m5d-vg-test '=== (s14-fetch-rotary-request-term) 1))
         (site (s14-fetch-rotary-at-one-of-the-sites pc *s14-rotary-sites*))
         (sine (s14-fetch-rotary-at-one-of-the-sites pc *s14-sine-sites*))
         (addr (svex-call 'concat (list 2 i (svex-call 'concat (list 7 pos sine)))))
         (guard (m5d-vg-all (list enabled site (m5d-vg-test '=== age 0)))))
    (list guard addr pc age i pos)))

(defund s14-fetch-rotary-cursor-address-miter ()
  (let ((terms (s14-fetch-rotary-cursor-addr-terms)))
    (m5d-kv-specialize
      (s14-effect-when-equal (car terms) 1
        (s14-public-bit-difference (s14-fetch-rotary-address-term) (cadr terms)) 0))))

(defund s14-fetch-rotary-cursor-address-mask ()
  (m5d-vg-masks
   (svexlist-variable-mask-alist
     (cons (s14-fetch-rotary-request-term) (cddr (s14-fetch-rotary-cursor-addr-terms))))))

(make-event
 (let* ((term (s14-fetch-rotary-cursor-address-miter))
        (masks (s14-fetch-rotary-cursor-address-mask))
        (proof (s14-public-proof-for-difference term masks)))
   (value
    `(defthmd s14-fit14-enabled-rotary-address-compares-to-the-original-cursor
       (implies (svex-env-boolmasks-ok env (s14-fetch-rotary-cursor-address-mask))
         (equal (svex-eval (s14-fetch-rotary-cursor-address-miter) env) 0))
       :hints (("Goal"
         :use ((:instance s14-snapshot-verified-miter-is-zero-for-every-board-state
                 (term (s14-fetch-rotary-cursor-address-miter))
                 (bools (s14-fetch-rotary-cursor-address-mask)) (proof ',proof)))
         :in-theory (union-theories '((:e s14-fetch-rotary-cursor-address-miter)
                     (:e s14-fetch-rotary-cursor-address-mask)
                     (:e s14-snapshot-verified-proof) (:e svar-boolmasks-p))
                    (theory 'minimal-theory))
         :do-not-induct t))))))

(defthmd s14-fit14-enabled-rotary-address-is-the-typed-cursor-address
  (let* ((env (s14-public-native-base 1 rx prior))
         (terms (s14-fetch-rotary-cursor-addr-terms))
         (pre (s14-public-native-pre prior 1 rx))
         (pins (nth 4 (s14-fetch-rotary-lane))))
    (implies (and (svex-env-boolmasks-ok env (s14-fetch-rotary-cursor-address-mask))
                  (equal (svex-eval (car terms) env) 1))
      (equal (s14-probe-word pins pre)
             (s14-snapshot-classify-strobes (svex-eval (cadr terms) env)))))
  :hints (("Goal"
    :use ((:instance s14-fit14-enabled-rotary-address-compares-to-the-original-cursor
             (env (s14-public-native-base 1 rx prior)))
          (:instance m5d-kv-specialization-respects-the-actual-native-parameter-environment
             (term (s14-effect-when-equal (car (s14-fetch-rotary-cursor-addr-terms)) 1
                     (s14-public-bit-difference (s14-fetch-rotary-address-term)
                       (cadr (s14-fetch-rotary-cursor-addr-terms))) 0)))
          (:instance s14-effect-compiled-data-and-address-contacts-preserve-every-observer-digit
             (wires (nth 4 (s14-fetch-rotary-lane))) (rst 1)))
    :in-theory (union-theories '(s14-fetch-rotary-cursor-address-miter s14-fetch-rotary-address-term
                  s14-effect-fit-selects-on-real-four-valued-equality
                  s14-public-bit-difference-means-unequal svex-eval-of-quoted (:e svex-kind)
                  (:e svex-quote->val) (:e equal) (:e nth) (:e s14-fetch-rotary-lane)
                  (:e s14-effect-word-contacts-listed))
                 (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
