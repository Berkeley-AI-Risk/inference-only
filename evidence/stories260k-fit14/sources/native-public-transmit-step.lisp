(in-package "SV")
(include-book "native-public-tx-arguments" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))
(defund s14-public-transmit-clock (env)
 (let ((s (s14-fitted-transmitter-view env)) (r (s14-public-low-response-values env)))
  (s14-transmit-step s (svex-env-lookup "service_rst_n" env) (car r) (cadr r) (caddr r))))
(defun s14-public-serializer-values-known (s)
 (b* (((list send idx kind lo hi crc) (car s)))
  (and (bitp send) (unsigned-byte-p 3 idx) (unsigned-byte-p 8 kind)
       (unsigned-byte-p 8 lo) (unsigned-byte-p 8 hi) (unsigned-byte-p 8 crc))))
(defund s14-public-transmit-clock-known (env)
 (and (bitp (svex-env-lookup "service_rst_n" env)) (bitp (car (s14-public-low-response-values env)))
      (s14-public-serializer-values-known (s14-fitted-transmitter-view env))))
(local (defthmd s14-public-alist-has-as-many-evaluations-as-entries
 (implies (svex-alist-p terms)
  (and (equal (len (strip-cdrs (svex-alist-eval terms env))) (len terms))
       (true-listp (strip-cdrs (svex-alist-eval terms env)))))
 :hints (("Goal" :induct (len terms) :in-theory (e/d (svex-alist-p svex-alist-eval strip-cdrs len true-listp) (svex-eval))))))
(local (defthmd s14-public-six-response-and-three-input-shapes
 (b* ((s (s14-fitted-transmitter-view env)) (r (s14-public-low-response-values env)))
  (and (equal (len (car s)) 6) (true-listp (car s)) (equal (len (cadr s)) 4) (true-listp (cadr s))
       (equal (len r) 3) (true-listp r)))
 :hints (("Goal" :use ((:instance s14-public-alist-has-as-many-evaluations-as-entries
   (terms (s14-public-terms-of-fields *s14-public-serializer-state* :old)))
  (:instance s14-public-alist-has-as-many-evaluations-as-entries
   (terms (s14-public-terms-of-fields *s14-public-tx-state* :old)))
  (:instance s14-public-alist-has-as-many-evaluations-as-entries
   (terms (s14-public-terms-of-fields *s14-public-reply-source* :low))))
  :in-theory (union-theories '(s14-fitted-transmitter-view s14-public-low-response-values s14-public-state-view
    (:e s14-public-terms-of-fields) (:e svex-alist-p) (:e len) car-cons cdr-cons) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))
(local (defthmd s14-public-list-3-entries
 (implies (and (true-listp x) (equal (len x) 3)) (equal (list (car x) (car (cdr x)) (car (cdr (cdr x)))) x))
 :hints (("Goal" :cases ((consp x) (consp (cdr x)) (consp (cdr (cdr x))) (consp (cdr (cdr (cdr x)))))
   :expand ((len x) (true-listp x) (len (cdr x)) (true-listp (cdr x)) (len (cdr (cdr x))) (true-listp (cdr (cdr x))) (len (cdr (cdr (cdr x)))) (true-listp (cdr (cdr (cdr x)))))
   :in-theory (enable len true-listp) :do-not-induct t))))
(local (defthmd s14-public-list-4-entries
 (implies (and (true-listp x) (equal (len x) 4)) (equal (list (car x) (car (cdr x)) (car (cdr (cdr x))) (car (cdr (cdr (cdr x))))) x))
 :hints (("Goal" :cases ((consp x) (consp (cdr x)) (consp (cdr (cdr x))) (consp (cdr (cdr (cdr x)))) (consp (cdr (cdr (cdr (cdr x))))))
   :expand ((len x) (true-listp x) (len (cdr x)) (true-listp (cdr x)) (len (cdr (cdr x))) (true-listp (cdr (cdr x))) (len (cdr (cdr (cdr x)))) (true-listp (cdr (cdr (cdr x)))) (len (cdr (cdr (cdr (cdr x))))) (true-listp (cdr (cdr (cdr (cdr x))))))
   :in-theory (enable len true-listp) :do-not-induct t))))
(local (defthmd s14-public-list-6-entries
 (implies (and (true-listp x) (equal (len x) 6)) (equal (list (car x) (car (cdr x)) (car (cdr (cdr x))) (car (cdr (cdr (cdr x)))) (car (cdr (cdr (cdr (cdr x))))) (car (cdr (cdr (cdr (cdr (cdr x))))))) x))
 :hints (("Goal" :cases ((consp x) (consp (cdr x)) (consp (cdr (cdr x))) (consp (cdr (cdr (cdr x)))) (consp (cdr (cdr (cdr (cdr x))))) (consp (cdr (cdr (cdr (cdr (cdr x)))))) (consp (cdr (cdr (cdr (cdr (cdr (cdr x))))))))
   :expand ((len x) (true-listp x) (len (cdr x)) (true-listp (cdr x)) (len (cdr (cdr x))) (true-listp (cdr (cdr x))) (len (cdr (cdr (cdr x)))) (true-listp (cdr (cdr (cdr x)))) (len (cdr (cdr (cdr (cdr x))))) (true-listp (cdr (cdr (cdr (cdr x))))) (len (cdr (cdr (cdr (cdr (cdr x)))))) (true-listp (cdr (cdr (cdr (cdr (cdr x)))))) (len (cdr (cdr (cdr (cdr (cdr (cdr x))))))) (true-listp (cdr (cdr (cdr (cdr (cdr (cdr x))))))))
   :in-theory (enable len true-listp) :do-not-induct t))))
(local (defthmd s14-public-append-three-entering-ports
 (implies (and (true-listp r) (equal (len r) 3))
   (equal (append r (list ready rst)) (list (car r) (cadr r) (caddr r) ready rst)))
 :hints (("Goal" :use ((:instance s14-public-list-3-entries (x r)))
  :in-theory (union-theories '(binary-append car-cons cdr-cons (:e binary-append) (:e consp)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))
(local (defthmd s14-public-evaluated-reply-plus-port-list
 (b* ((s (s14-fitted-transmitter-view env)) (r (s14-public-low-response-values env))
      (ready (car (s14-tx-outputs (cadr s)))) (rst (svex-env-lookup "service_rst_n" env)))
  (equal (s14-public-serializer-reference-inputs env)
    (pairlis$ *s14-reply-signals* (append (car s) (list (car r) (cadr r) (caddr r) ready rst)))))
 :hints (("Goal" :use (s14-public-six-response-and-three-input-shapes)
  :in-theory (union-theories '(s14-public-serializer-reference-inputs s14-public-append-three-entering-ports)
                 (theory 'minimal-theory)) :do-not-induct t))))
(local (defthmd s14-public-compact-six-equal-by-symbolic-scalar-types
 (implies (and (true-listp regs) (equal (len regs) 6) (s14-public-serializer-values-known (list regs unit))
       (bitp reply) (bitp rst))
  (let ((e (pairlis$ *s14-reply-signals* (append regs (list reply nextkind tok ready rst)))))
   (equal (svexlist-eval *s14-compact-serializer-eqs* e) (svexlist-eval *s14-serializer-eqs* e))))
 :hints (("Goal" :use ((:instance s14-public-list-6-entries (x regs))
     (:instance s14-compact-serializer-gives-all-six-original-registers
     (sending (car regs)) (idx (cadr regs)) (kind (caddr regs)) (low (cadddr regs))
     (high (car (cddddr regs))) (crc (cadr (cddddr regs)))))
     :in-theory (union-theories '(s14-public-serializer-values-known binary-append car-cons cdr-cons
               (:e consp) (:e binary-append)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd s14-public-compact-expression-list-is-actual-transmit-step
 (implies (s14-public-transmit-clock-known env)
   (equal (svexlist-eval *s14-compact-serializer-eqs* (s14-public-serializer-reference-inputs env))
          (car (s14-public-transmit-clock env))))
 :hints (("Goal" :use (s14-public-six-response-and-three-input-shapes s14-public-evaluated-reply-plus-port-list
      (:instance s14-public-compact-six-equal-by-symbolic-scalar-types
       (regs (car (s14-fitted-transmitter-view env))) (unit (cadr (s14-fitted-transmitter-view env)))
       (reply (car (s14-public-low-response-values env))) (nextkind (cadr (s14-public-low-response-values env)))
       (tok (caddr (s14-public-low-response-values env)))
       (ready (car (s14-tx-outputs (cadr (s14-fitted-transmitter-view env))))) (rst (svex-env-lookup "service_rst_n" env))))
   :in-theory (union-theories '(s14-public-transmit-clock s14-transmit-step s14-public-transmit-clock-known
         s14-public-serializer-values-known car-cons cdr-cons) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))
(defthmd s14-public-unit-expression-list-is-actual-transmit-step
 (equal (svexlist-eval *s14-tx-regs* (s14-public-unit-reference-inputs env))
        (cadr (s14-public-transmit-clock env)))
 :hints (("Goal" :use (s14-public-evaluated-reply-plus-port-list)
    :in-theory (union-theories '(s14-public-unit-reference-inputs s14-public-transmit-clock s14-transmit-step
         s14-tx-next car-cons cdr-cons) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(defthmd s14-native-transmitter-view-has-source-field-lengths
 (let ((a (s14-public-state-view *s14-public-serializer-state* env)) (b (s14-public-state-view *s14-public-tx-state* env)))
  (and (equal (len a) 6) (true-listp a) (equal (len b) 4) (true-listp b)))
 :hints (("Goal" :use (s14-public-six-response-and-three-input-shapes)
       :in-theory (union-theories '(s14-fitted-transmitter-view car-cons cdr-cons) (theory 'minimal-theory)))))
