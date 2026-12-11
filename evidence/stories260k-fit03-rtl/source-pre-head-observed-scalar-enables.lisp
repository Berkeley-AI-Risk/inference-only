(in-package "SV")
(include-book "source-pre-head-scalar-fetch-controls"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-core-observer-probes"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "std/lists/repeat" :dir :system))
(local (include-book "centaur/sv/svex/alist-thms" :dir :system))
(local (include-book "centaur/sv/svex/env-ops" :dir :system))

(defund s03-scalar-observer-fetch-paths (bank)
  (s260-scalar-fetch-ports (nth 4 (s03-scalar-bank-row bank))
    (concatenate 'string (cadr (assoc-eq bank *s14-operand-ports*)) "_bit")))

(local (defund s03-a-scalar-fetch-group-uses-the-source-control-p (bank)
  (b* ((row (s03-scalar-bank-row bank))
       (paths (s03-scalar-observer-fetch-paths bank))
       (gate (list (cons "core" (cadr row)))))
    (and (consp paths)
         (s03-known-measured-paths-p paths *s03-work-probe-equations*)
         (s03-known-measured-paths-p gate *s03-work-probe-equations*)
         (not (intersectp-equal (s03-output-keys paths)
                                (svex-alist-keys *s03-extra-core-effect-probe-equations*)))
         (s03-core-probe-miters-pass-p
          (s03-work-low-equations paths)
          (repeat (len paths) (car (s03-work-low-equations gate))))))))

(local (defun s03-all-scalar-fetch-groups-use-the-source-controls-p (banks)
  (or (endp banks)
      (and (s03-a-scalar-fetch-group-uses-the-source-control-p (caar banks))
           (s03-all-scalar-fetch-groups-use-the-source-controls-p (cdr banks))))))

(local (defthmd s03-a-checked-scalar-pair-selects-one-of-the-compared-fetch-groups
  (implies (and (assoc-equal bank banks)
                (s03-all-scalar-fetch-groups-use-the-source-controls-p banks))
    (s03-a-scalar-fetch-group-uses-the-source-control-p bank))
  :hints (("Goal" :induct (assoc-equal bank banks)
           :in-theory (enable s03-all-scalar-fetch-groups-use-the-source-controls-p)))))

(local (defthmd s03-evaluating-a-repeated-svex-fetch-gate-repeats-its-wire-value
  (equal (svexlist-eval (repeat n expr) env) (repeat n (svex-eval expr env)))
  :hints (("Goal" :induct (repeat n expr)
           :in-theory (enable repeat svexlist-eval)))))

(local (defthmd s03-the-observer-value-list-uses-unshadowed-work-contacts
  (implies (not (intersectp-equal (s03-output-keys paths) (svex-alist-keys equations)))
    (equal (s260-port-values paths (append (svex-alist-eval equations clock-env) pre))
           (s03-measured-paths paths pre)))
  :hints (("Goal" :induct (len paths)
           :in-theory (e/d (s03-output-keys s03-measured-paths s260-port-values intersectp-equal
                            svex-env-boundp-of-svex-alist-eval svex-env-lookup-of-append svex-lookup
                            acl2::alist-keys-member-hons-assoc-equal)
                           (svex-env-lookup svex-alist-eval svex-alist-keys svex-env-boundp))))))

(local (defthmd s03-one-compared-scalar-control-expression-is-the-named-work-contact
  (let ((paths (list (cons "core" gate))))
    (implies (s03-known-measured-paths-p paths *s03-work-probe-equations*)
      (equal (svex-eval (car (s03-work-low-equations paths)) env)
             (s03-head-contact gate (mv-nth 1 (s03-work-edge env))))))
  :hints (("Goal"
           :use ((:instance s03-work-low-equations-denote-the-expanded-pre-probes
                            (paths (list (cons "core" gate))))
                 (:instance car-of-svexlist-eval
                            (x (s03-work-low-equations (list (cons "core" gate))))))
           :in-theory (set-difference-theories
                        (union-theories '(s03-measured-paths s03-head-contact
                                          4vec-equiv 4vec-fix-of-4vec 4vec-p-of-svex-env-lookup return-type-of-svex-eval.val
                                          (:t svex-eval) car-cons cdr-cons (:e endp))
                                        (theory 'minimal-theory))
                        '(mv-nth))
           :do-not '(preprocess)
           :do-not-induct t))))

(local (defthmd s03-the-fitted-scalar-observer-fetch-group-repeats-its-own-measured-gate
  (b* (((mv & pre post) (s03-work-edge env))
       ((mv observed-pre &) (s03-core-effect-probe-pair env pre post))
       (paths (s03-scalar-observer-fetch-paths bank))
       (gate (cadr (s03-scalar-bank-row bank))))
    (implies (s03-a-scalar-fetch-group-uses-the-source-control-p bank)
      (and (consp paths)
           (equal (s260-port-values paths observed-pre)
                  (repeat (len paths) (s03-head-contact gate pre))))))
  :hints (("Goal"
           :use ((:instance s03-the-observer-value-list-uses-unshadowed-work-contacts
                            (paths (s03-scalar-observer-fetch-paths bank))
                            (equations *s03-extra-core-effect-probe-equations*)
                            (clock-env (acons "clk" 0 env))
                            (pre (mv-nth 1 (s03-work-edge env))))
                 (:instance s03-core-probe-miters-denote
                            (xs (s03-work-low-equations (s03-scalar-observer-fetch-paths bank)))
                            (ys (repeat (len (s03-scalar-observer-fetch-paths bank))
                                  (car (s03-work-low-equations (list (cons "core" (cadr (s03-scalar-bank-row bank)))))))))
                 (:instance s03-work-low-equations-denote-the-expanded-pre-probes
                            (paths (s03-scalar-observer-fetch-paths bank)))
                 (:instance s03-one-compared-scalar-control-expression-is-the-named-work-contact
                            (gate (cadr (s03-scalar-bank-row bank)))))
           :in-theory (union-theories '(s03-a-scalar-fetch-group-uses-the-source-control-p
                                        s03-evaluating-a-repeated-svex-fetch-gate-repeats-its-wire-value
                                        s03-core-effect-probe-pair s03-measured-paths s03-head-contact
                                        car-cons cdr-cons mv-nth (:e zp) (:e endp))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(local (defthmd s03-the-observer-merges-repeated-defined-scalar-gates-to-one-bit
  (implies (and (consp paths) (bitp gate))
    (equal (s260-common-enable (repeat (len paths) gate)) gate))
  :hints (("Goal" :induct (len paths)
           :in-theory (enable s260-common-enable repeat len remove-equal bitp)))))

(defthmd s03-the-observed-scalar-fetch-enable-is-the-actual-source-fetch-control
  (b* (((mv & pre post) (s03-work-edge env))
       ((mv observed-pre &) (s03-core-effect-probe-pair env pre post))
       (row (s03-scalar-bank-row bank))
       (gate (s03-head-contact (cadr row) pre)))
    (implies (and row (bitp gate))
      (equal (s260-common-enable (s260-port-values (s03-scalar-observer-fetch-paths bank) observed-pre))
             gate)))
  :hints (("Goal"
           :use ((:instance s03-a-checked-scalar-pair-selects-one-of-the-compared-fetch-groups
                            (banks *s14-scalar-bank-list*))
                 s03-the-fitted-scalar-observer-fetch-group-repeats-its-own-measured-gate
                 (:instance s03-the-observer-merges-repeated-defined-scalar-gates-to-one-bit
                            (paths (s03-scalar-observer-fetch-paths bank))
                            (gate (s03-head-contact (cadr (s03-scalar-bank-row bank))
                                    (mv-nth 1 (s03-work-edge env))))))
           :in-theory (set-difference-theories
                        (union-theories '(s03-scalar-bank-row (:e s03-all-scalar-fetch-groups-use-the-source-controls-p))
                                        (theory 'minimal-theory))
                        '(mv-nth))
           :do-not '(preprocess)
           :do-not-induct t)))
