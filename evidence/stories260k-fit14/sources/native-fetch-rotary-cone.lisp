(in-package "SV")

(include-book "native-fetch-observer-pins" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-effect-tape-direct" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-effect-command-pins" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "routed-kv-state-forms" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "fixed-storage" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))

(defund s14-fetch-rotary-lane ()
  (nth 43 acl2::*s14-native-event-lanes*))

(assert-event (and (eq (car (s14-fetch-rotary-lane)) :rotary)
                   (equal (nth 1 (s14-fetch-rotary-lane)) 0)
                   (equal (nth 8 (s14-fetch-rotary-lane)) 1)
                   (equal (len (nth 4 (s14-fetch-rotary-lane))) 10)
                   (equal (len (nth 6 (s14-fetch-rotary-lane))) 16)))

(defun s14-fetch-compiled-post-vector (wires)
  (if (endp wires) 0
    (svex-call 'concat
      (list 1 (s14-snapshot-code-bit (s14-fetch-actual-post-form (car wires)))
            (s14-fetch-compiled-post-vector (cdr wires))))))

(defund s14-fetch-rotary-request-term ()
  (s14-public-pre-contact (nth 2 (s14-fetch-rotary-lane))))

(defund s14-fetch-rotary-address-term ()
  (s14-effect-word-expression (nth 4 (s14-fetch-rotary-lane))))

(defund s14-fetch-rotary-post-term ()
  (s14-fetch-compiled-post-vector (nth 6 (s14-fetch-rotary-lane))))

(defund s14-fetch-rotary-prom-term ()
  (let ((address (svex-call 'concat (list 4 0 (s14-fetch-rotary-address-term)))))
    (svex-call 'partsel (list address 16 (svex-quote (car *s14-native-rotary*))))))

(defund s14-fetch-rotary-observation-miter ()
  (m5d-kv-specialize
    (s14-effect-when-equal (s14-fetch-rotary-request-term) 1
      (s14-public-bit-difference (s14-fetch-rotary-post-term)
                                 (s14-fetch-rotary-prom-term))
      0)))

(defund s14-fetch-rotary-observation-masks ()
  (m5d-vg-masks
   (svexlist-variable-mask-alist
    (list (s14-fetch-rotary-request-term) (s14-fetch-rotary-address-term)))))

(make-event
 (let* ((term (s14-fetch-rotary-observation-miter))
        (masks (s14-fetch-rotary-observation-masks))
        (proof (s14-public-proof-for-difference term masks)))
   (value
    `(defthmd s14-enabled-rotary-observer-equations-select-the-authentic-prom
       (implies (svex-env-boolmasks-ok env (s14-fetch-rotary-observation-masks))
         (equal (svex-eval (s14-fetch-rotary-observation-miter) env) 0))
       :hints (("Goal"
         :use ((:instance s14-snapshot-verified-miter-is-zero-for-every-board-state
                 (term (s14-fetch-rotary-observation-miter))
                 (bools (s14-fetch-rotary-observation-masks)) (proof ',proof)))
         :in-theory (union-theories '((:e s14-fetch-rotary-observation-miter)
                     (:e s14-fetch-rotary-observation-masks)
                     (:e s14-snapshot-verified-proof) (:e svar-boolmasks-p))
                    (theory 'minimal-theory))
         :do-not-induct t))))))
