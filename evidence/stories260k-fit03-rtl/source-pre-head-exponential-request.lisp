(in-package "SV")
(include-book "source-pre-head-trained-exponential"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-execution-ports"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(defconst *s03-exponential-request-input-paths* '(("core" . "live") ("core" . "age") ("core" . "op")))
(local (defconst *s03-exponential-request-locals* '("live" "age" "op")))
(local (defconst *s03-exponential-request-forms*
  '((bitand (bitand (concat 1 "live" 0) (== (concat 7 "age" 0) 1)) (== (concat 4 "op" 0) 2)))))

(local (defthmd s03-the-compiled-exponential-request-is-the-checked-live-age-and-opcode-gate
  (s260-rom-equivalent-p 64 t
    (list (car (s03-exponential-pre-equations *s03-physical-exp-input-paths*)))
    (s03-pre-probe-cut-expressions *s03-exponential-request-locals* *s03-exponential-request-input-paths*
                                   *s03-exponential-request-forms*))
  :hints (("Goal"
           :in-theory (union-theories '((:e s260-rom-equivalent-p) (:e s03-exponential-pre-equations)
                                        (:e s03-pre-probe-cut-expressions) (:e car) (:e cons))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-exponential-request-form-evaluates-with-its-three-observed-inputs
  (equal (svexlist-eval (s03-pre-probe-cut-expressions *s03-exponential-request-locals* *s03-exponential-request-input-paths*
                                                     *s03-exponential-request-forms*) env)
         (svexlist-eval *s03-exponential-request-forms*
                        (pairlis$ *s03-exponential-request-locals*
                                  (s03-measured-paths *s03-exponential-request-input-paths* (mv-nth 1 (s03-work-edge env))))))
  :hints (("Goal"
           :use ((:instance s03-work-low-equations-denote-the-expanded-pre-probes
                            (paths *s03-exponential-request-input-paths*))
                 (:instance svex-alist-eval-of-pairlis$
                            (keys *s03-exponential-request-locals*)
                            (vals (s03-work-low-equations *s03-exponential-request-input-paths*))))
           :in-theory (union-theories '(s03-pre-probe-cut-expressions return-last
                                        svexlist-eval-of-svexlist-subst svexlist-rewrite-top-correct
                                        (:e s03-known-measured-paths-p) (:e svarlist-p) (:e len) (:e s03-work-low-equations))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-a-nonempty-expression-vector-has-the-expected-first-value
  (implies (consp expressions)
    (equal (car (svexlist-eval expressions env)) (svex-eval (car expressions) env)))
  :hints (("Goal" :expand ((svexlist-eval expressions env))
           :in-theory (union-theories '(car-cons) (theory 'minimal-theory))))))

(local (defthmd s03-the-first-exponential-input-probe-is-the-request-value
  (equal (svexlist-eval (list (car (s03-exponential-pre-equations *s03-physical-exp-input-paths*))) env)
         (list (car (s03-physical-exp-input-values env))))
  :hints (("Goal"
           :use ((:instance s03-a-nonempty-expression-vector-has-the-expected-first-value
                            (expressions (s03-exponential-pre-equations *s03-physical-exp-input-paths*))))
           :in-theory (union-theories '(s03-physical-exp-input-values svexlist-eval-of-cons svexlist-eval-nil
                                        (:e s03-exponential-pre-equations) (:e consp) car-cons)
                                      (theory 'minimal-theory))))))

(local (fgl::def-fgl-thm s03-the-exponential-request-gate-is-true-only-at-the-live-lookup-fetch-clock
  (implies (and (bitp live) (unsigned-byte-p 7 age) (unsigned-byte-p 4 op))
    (equal (svexlist-eval *s03-exponential-request-forms*
                         (pairlis$ *s03-exponential-request-locals* (list live age op)))
           (list (if (and (equal live 1) (equal age 1) (equal op 2)) 1 0))))
  :rule-classes nil))

(defthm stories260k-fit03-the-measured-exponential-request-fires-exactly-on-a-live-age-one-lookup
  (implies (and (bitp live) (unsigned-byte-p 7 age) (unsigned-byte-p 4 op)
                (equal (s03-measured-paths *s03-exponential-request-input-paths* (mv-nth 1 (s03-work-edge env)))
                       (list live age op)))
    (equal (car (s03-physical-exp-input-values env))
           (if (and (equal live 1) (equal age 1) (equal op 2)) 1 0)))
  :hints (("Goal"
           :use (s03-the-compiled-exponential-request-is-the-checked-live-age-and-opcode-gate
                 s03-the-exponential-request-form-evaluates-with-its-three-observed-inputs
                 s03-the-first-exponential-input-probe-is-the-request-value
                 s03-the-exponential-request-gate-is-true-only-at-the-live-lookup-fetch-clock
                 (:instance s260-rom-equivalent-denotes (depth 64) (listp t)
                            (a (list (car (s03-exponential-pre-equations *s03-physical-exp-input-paths*))))
                            (b (s03-pre-probe-cut-expressions *s03-exponential-request-locals*
                                  *s03-exponential-request-input-paths* *s03-exponential-request-forms*))))
           :in-theory (union-theories '(car-cons cdr-cons cons-equal (:e equal)) (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)

(local (fgl::def-fgl-thm s03-the-only-pre-head-program-sites-decoding-the-exponential-lookup-are-two-attention-instructions
  (implies (and (unsigned-byte-p 8 pc) (< pc 98) (unsigned-byte-p 7 pos))
    (equal (equal (car (s14-progress-decode pc pos)) 2)
           (if (member-equal pc '(48 76)) t nil)))
  :rule-classes nil))

(local (defthmd s03-the-physical-exponential-request-reads-the-live-and-decoded-age-opcode-contacts
  (implies (and (equal (s03-measured-paths *s03-head-memory-control-input-paths* pre) (list pc age i j 1 store))
                (equal (s03-measured-paths *s03-pre-head-retirement-inputs* pre) (list age op)))
    (equal (s03-measured-paths *s03-exponential-request-input-paths* pre) (list 1 age op)))
  :hints (("Goal" :in-theory (e/d (s03-measured-paths) (svex-env-lookup))))))

(defthm stories260k-fit03-released-pre-head-clocks-request-the-exponential-lut-only-at-the-two-age-one-sites
  (b* ((env (s03-source-edge-environment prior pin common))
       (pre (mv-nth 1 (s03-work-edge env)))
       (cursor (list 1 0 pc age i j k ell pos limit)))
    (implies (and (s14-progress-domain cursor) (equal (s03-pre-head-saved-cursor prior) cursor)
                  (< pc 98) (equal (car pin) 1) (equal (s03-head-contact "cancel" pre) 0))
      (equal (car (s03-physical-exp-input-values env))
             (if (and (equal age 1) (member-equal pc '(48 76))) 1 0))))
  :hints (("Goal"
           :use ((:instance s03-a-progress-cursor-has-the-canonical-word-widths
                            (cursor (list 1 0 pc age i j k ell pos limit)))
                 s03-the-only-pre-head-program-sites-decoding-the-exponential-lookup-are-two-attention-instructions
                 stories260k-fit03-every-released-live-pre-head-clock-exposes-its-decoded-operation-and-actual-execution-contacts
                 (:instance s03-the-physical-exponential-request-reads-the-live-and-decoded-age-opcode-contacts
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pin common))))
                            (op (car (s14-progress-decode pc pos)))
                            (store (s03-head-contact "store" (mv-nth 1
                                     (s03-work-edge (s03-source-edge-environment prior pin common))))))
                 (:instance stories260k-fit03-the-measured-exponential-request-fires-exactly-on-a-live-age-one-lookup
                            (env (s03-source-edge-environment prior pin common))
                            (live 1) (op (car (s14-progress-decode pc pos)))))
           :in-theory (union-theories '(len true-listp nth car-cons cdr-cons member-equal (:e equal) (:e bitp)
                                        (:e zp) (:e binary-+) (:e <))
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
