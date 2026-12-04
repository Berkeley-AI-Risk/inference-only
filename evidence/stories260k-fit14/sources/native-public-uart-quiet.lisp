(in-package "SV")
(include-book "native-public-transmit-clock" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))
; The reply-kind input may carry any four-state value before dispatch.
; Compare the two original serializer computations including the TX child.
(fgl::def-fgl-thm s14-quiet-serializer-ignores-the-undriven-reply-kind
 (b* ((s (list (list sending i old-kind lo hi crc) unit)))
  (equal (s14-transmit-step s rst 0 kind tok)
         (s14-transmit-step s rst 0 0 tok)))
 :rule-classes nil)
(local (defthmd s14-known-six-uart-fields-are-exactly-six-values
 (implies (and (true-listp row) (equal (len row) 6))
   (equal (list (car row) (cadr row) (caddr row) (cadddr row) (nth 4 row) (nth 5 row)) row))
 :hints (("Goal" :in-theory (enable len nth true-listp)
          :expand ((len row) (len (cdr row)) (len (cddr row)) (len (cdddr row))
          (len (cddddr row)) (len (cdr (cddddr row))) (len (cddr (cddddr row))))
          :do-not-induct t))))
(defthmd s14-fitted-quiet-serializer-allows-a-numeric-placeholder
 (b* ((s (s14-fitted-transmitter-view env)))
  (equal (s14-transmit-step s rst 0 kind tok) (s14-transmit-step s rst 0 0 tok)))
 :hints (("Goal" :use (s14-native-transmitter-view-has-source-field-lengths
       (:instance s14-known-six-uart-fields-are-exactly-six-values (row (car (s14-fitted-transmitter-view env))))
       (:instance s14-quiet-serializer-ignores-the-undriven-reply-kind
        (sending (car (car (s14-fitted-transmitter-view env))))
        (i (cadr (car (s14-fitted-transmitter-view env)))) (old-kind (caddr (car (s14-fitted-transmitter-view env))))
        (lo (cadddr (car (s14-fitted-transmitter-view env)))) (hi (nth 4 (car (s14-fitted-transmitter-view env))))
        (crc (nth 5 (car (s14-fitted-transmitter-view env)))) (unit (cadr (s14-fitted-transmitter-view env)))))
    :in-theory (union-theories '(s14-fitted-transmitter-view car-cons cdr-cons) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
