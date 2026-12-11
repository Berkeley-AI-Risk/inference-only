(in-package "SV")
(include-book "source-pre-head-cache-read-mux"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-cache-selector"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(local (defthmd s03-the-ascending-cache-word-multiplexer-evaluates-the-composed-address-and-data
  (equal (svex-eval
           (svex-call 'concat
             (list 16 (svex-call 'partsel
                        (list (svex-call '* (list 16 (svex-call 'b- (list 1 sel)))) 16
                              (svex-call 'concat (list 32 (svex-call 'concat (list 16 high low)) '(-1 . 0)))))
                   0))
           env)
         (4vec-concat 16
           (4vec-part-select (4vec-times 16 (4vec-minus 1 (svex-eval sel env))) 16
             (4vec-concat 32 (4vec-concat 16 (svex-eval high env) (svex-eval low env)) '(-1 . 0)))
           0))
  :hints (("Goal"
           :in-theory (e/d (svex-eval-when-fncall svexlist-eval-of-cons svexlist-eval-nil
                            svex-apply 4veclist-nth-safe nth)
                           (svex-eval 4vec-concat 4vec-part-select 4vec-times 4vec-minus))
           :do-not-induct t))))

(local (defthmd s03-each-word-in-the-packed-cache-pair-is-its-exact-sixteen-bit-slice
  (and (equal (4vec-part-select 0 16 (4vec-concat 16 high low))
              (4vec-concat 16 high 0))
       (equal (4vec-part-select 16 16 (4vec-concat 16 high low))
              (4vec-concat 16 low 0)))
  :hints (("Goal"
           :in-theory (e/d (4vec-part-select 4vec-zero-ext 4vec-concat 4vec-rsh 4vec-shift-core
                            2vec-p 2vec->val 4vec->upper 4vec->lower
                            bitops::loghead-of-logapp-1 bitops::logtail-of-logapp-2)
                           (loghead logtail logapp))
           :do-not-induct t))))

(local (defthmd s03-a-defined-cache-bank-select-chooses-just-that-word
  (implies (and (bitp sel) (4vec-p high) (4vec-p low))
    (equal (4vec-concat 16
             (4vec-part-select (4vec-times 16 (4vec-minus 1 sel)) 16
               (4vec-concat 32 (4vec-concat 16 high low) '(-1 . 0)))
             0)
           (4vec-concat 16 (if (equal sel 1) high low) 0)))
  :hints (("Goal"
           :cases ((equal sel 1))
           :in-theory (e/d (bitp s260-read-under-high-extension s260-part-select-already-width
                           s03-each-word-in-the-packed-cache-pair-is-its-exact-sixteen-bit-slice)
                           (4vec-part-select 4vec-concat 4vec-times 4vec-minus))
           :do-not-induct t))))

(local (defthmd s03-reassembling-cache-bit-planes-produces-a-four-state-word
  (4vec-p (s03-cache-read-reassemble-word words))
  :hints (("Goal"
           :expand ((s03-cache-read-reassemble-word words))
           :in-theory (union-theories '(endp 4vec-p-of-4vec-concat (:e 4vec-p))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defthmd s03-the-cache-read-equation-with-a-defined-selector-returns-the-reassembled-half
  (let ((sel (svex-eval (car (s03-work-low-equations (list (s03-cache-read-selector-path bank)))) env)))
    (implies (bitp sel)
      (equal (svex-eval (s03-cache-read-mux-equation bank) env)
             (4vec-concat 16
               (s03-cache-read-reassemble-word
                 (svexlist-eval (s03-cache-read-half-q-equations bank sel 0 16) env))
               0))))
  :hints (("Goal"
           :use ((:instance s03-a-defined-cache-bank-select-chooses-just-that-word
                            (sel (svex-eval (car (s03-work-low-equations (list (s03-cache-read-selector-path bank)))) env))
                            (high (svex-eval (s03-cache-read-reassemble-equation
                                              (s03-cache-read-half-q-equations bank 1 0 16)) env))
                            (low (svex-eval (s03-cache-read-reassemble-equation
                                             (s03-cache-read-half-q-equations bank 0 0 16)) env))))
           :in-theory (union-theories '(s03-cache-read-mux-equation
                                        s03-the-ascending-cache-word-multiplexer-evaluates-the-composed-address-and-data
                                        s03-the-cache-plane-reassembly-equation-concatenates-the-registered-bits
                                        s03-reassembling-cache-bit-planes-produces-a-four-state-word
                                        (:type-prescription svex-eval) bitp (:e bitp) (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t)))

(local (defthmd s03-the-single-read-selector-observation-is-the-last-selector-input
  (equal (car (s03-measured-paths (list (s03-cache-read-selector-path bank)) pre))
         (caddr (s03-measured-paths (s03-cache-selector-paths bank) pre)))
  :hints (("Goal"
           :cases ((eq bank :kc))
           :in-theory (e/d (s03-cache-read-selector-path s03-cache-selector-paths s03-measured-paths)
                           (svex-env-lookup))))))

(local (defthmd s03-the-selector-projection-has-one-known-core-contact
  (let* ((paths (list (s03-cache-read-selector-path bank)))
         (equations (s03-work-low-equations paths)))
    (and (s03-known-measured-paths-p paths *s03-work-probe-equations*) (consp equations)))
  :hints (("Goal"
           :cases ((eq bank :kc))
           :in-theory (union-theories '(s03-cache-read-selector-path (:e eq) (:e equal) (:e consp)
                                        (:e s03-work-low-equations) (:e s03-known-measured-paths-p))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-first-evaluated-expression-is-the-value-of-the-first-expression
  (implies (consp expressions)
    (equal (car (svexlist-eval expressions env)) (svex-eval (car expressions) env)))
  :hints (("Goal" :in-theory (enable svexlist-eval)))))

(defthm stories260k-fit03-the-configured-cache-read-output-is-the-half-selected-by-saved-state
  (b* ((env (s03-source-edge-environment prior pins common))
       ((mv & pre &) (s03-work-edge env))
       (sel (s03-cache-selector-saved bank prior)))
    (implies (and (member-equal bank '(:kc :vc)) (bitp sel))
      (equal (s03-measured-paths (list (s03-cache-read-data-path bank)) pre)
             (list (4vec-concat 16
                     (s03-cache-read-reassemble-word
                       (svexlist-eval (s03-cache-read-half-q-equations bank sel 0 16) env))
                     0)))))
  :hints (("Goal"
           :use (s03-the-selector-projection-has-one-known-core-contact
                 stories260k-fit03-the-physical-cache-selector-captures-the-enabled-read-address-half
                 (:instance s03-the-single-read-selector-observation-is-the-last-selector-input
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                 (:instance s03-work-low-equations-denote-the-expanded-pre-probes
                            (paths (list (s03-cache-read-selector-path bank)))
                            (env (s03-source-edge-environment prior pins common)))
                 (:instance s03-the-cache-read-equation-with-a-defined-selector-returns-the-reassembled-half
                            (env (s03-source-edge-environment prior pins common)))
                 (:instance stories260k-fit03-the-measured-cache-word-output-is-the-addressed-half-of-the-registered-bit-planes
                            (env (s03-source-edge-environment prior pins common))))
           :in-theory (union-theories '(s03-the-first-evaluated-expression-is-the-value-of-the-first-expression)
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
