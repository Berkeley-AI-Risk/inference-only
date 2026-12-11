(in-package "SV")
(include-book "source-pre-head-cache-configured-state"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-cache-plane-wiring"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-cache-ports"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-cache-saved-state"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defund s03-cache-plane-bus-observations (prefix pre old)
  (b* ((bank (if (s03-cache-plane-is-key-p prefix) :kc :vc))
       ((list re ra we wa) (s03-pre-head-cache-controls bank pre)))
    (list we re wa ra (s03-head-contact "result" pre) (cadr old))))

(local (defund s03-cache-core-control-paths (prefix)
  (if (s03-cache-plane-is-key-p prefix)
      '(("core" . "kc_we") ("core" . "kc_re") ("core" . "kc_wa") ("core" . "kc_ra") ("core" . "result"))
    '(("core" . "vc_we") ("core" . "vc_re") ("core" . "vc_wa") ("core" . "vc_ra") ("core" . "result")))))

(local (defund s03-checked-cache-plane-input-projection-p (prefix)
  (let ((bus (s03-cache-plane-bus-output-equations prefix))
        (saved (s03-cache-plane-saved-equations prefix)))
    (and (equal (len bus) 6) (equal (len saved) 2)
         (s03-composed-core-term-lists-match-p
           (s03-cache-plane-input-equations prefix)
           (append (take 5 bus) (list (cadr saved) (car saved))))
         (s03-composed-core-term-lists-match-p
           (s03-cache-plane-bus-input-equations prefix)
           (append (s03-work-low-equations (s03-cache-core-control-paths prefix)) (list (cadr saved))))))))

(local (defun s03-all-cache-plane-input-projections-checked-p (prefixes)
  (if (endp prefixes) t
    (and (s03-checked-cache-plane-input-projection-p (car prefixes))
         (s03-all-cache-plane-input-projections-checked-p (cdr prefixes))))))

(local (defthmd s03-the-sixty-four-caches-have-the-checked-port-projections
  (s03-all-cache-plane-input-projections-checked-p (s260-cache-planes))
  :hints (("Goal"
           :in-theory (union-theories '((:e s03-all-cache-plane-input-projections-checked-p) (:e s260-cache-planes))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-a-member-of-the-checked-cache-inventory-has-its-checked-ports
  (implies (and (member-equal prefix prefixes) (s03-all-cache-plane-input-projections-checked-p prefixes))
    (s03-checked-cache-plane-input-projection-p prefix))
  :hints (("Goal"
           :induct (s03-all-cache-plane-input-projections-checked-p prefixes)
           :in-theory (union-theories '(s03-all-cache-plane-input-projections-checked-p member-equal endp)
                                      (theory 'minimal-theory))))))

(local (defthmd s03-evaluating-a-probe-prefix-uses-exactly-the-corresponding-words
  (implies (and (natp n) (<= n (len forms)))
    (equal (svexlist-eval (take n forms) env) (take n (svexlist-eval forms env))))
  :hints (("Goal" :induct (take n forms)
           :in-theory (enable take len svexlist-eval)))))

(local (defthmd s03-evaluating-the-two-saved-plane-ports-preserves-order
  (implies (equal (len forms) 2)
    (and (equal (svex-eval (car forms) env) (car (svexlist-eval forms env)))
         (equal (svex-eval (cadr forms) env) (cadr (svexlist-eval forms env)))))
  :hints (("Goal"
           :cases ((consp forms) (consp (cdr forms)))
           :in-theory (enable len svexlist-eval)
           :do-not-induct t))))

(local (defthmd s03-the-physical-plane-input-projections-evaluate-to-the-bus-and-prior-state
  (let* ((bus (s03-cache-plane-bus-output-equations prefix))
         (saved (s03-cache-plane-saved-equations prefix))
         (old (svexlist-eval saved env)))
    (implies (member-equal prefix (s260-cache-planes))
      (and (equal (svexlist-eval (s03-cache-plane-input-equations prefix) env)
                  (append (take 5 (svexlist-eval bus env)) (list (cadr old) (car old))))
           (equal (svexlist-eval (s03-cache-plane-bus-input-equations prefix) env)
                  (append (svexlist-eval (s03-work-low-equations (s03-cache-core-control-paths prefix)) env)
                          (list (cadr old)))))))
  :hints (("Goal"
           :use (s03-the-sixty-four-caches-have-the-checked-port-projections
                 (:instance s03-a-member-of-the-checked-cache-inventory-has-its-checked-ports
                            (prefixes (s260-cache-planes)))
                 (:instance s03-composed-core-term-list-comparison-denotes-equal-four-state-values
                            (as (s03-cache-plane-input-equations prefix))
                            (bs (append (take 5 (s03-cache-plane-bus-output-equations prefix))
                                  (list (cadr (s03-cache-plane-saved-equations prefix))
                                        (car (s03-cache-plane-saved-equations prefix))))))
                 (:instance s03-composed-core-term-list-comparison-denotes-equal-four-state-values
                            (as (s03-cache-plane-bus-input-equations prefix))
                            (bs (append (s03-work-low-equations (s03-cache-core-control-paths prefix))
                                  (list (cadr (s03-cache-plane-saved-equations prefix))))))
                 (:instance s03-evaluating-a-probe-prefix-uses-exactly-the-corresponding-words
                            (n 5) (forms (s03-cache-plane-bus-output-equations prefix)))
                 (:instance s03-evaluating-the-two-saved-plane-ports-preserves-order
                            (forms (s03-cache-plane-saved-equations prefix))))
           :in-theory (union-theories '(s03-checked-cache-plane-input-projection-p
                                        svexlist-eval-of-append svexlist-eval-of-cons svexlist-eval-nil
                                        (:e equal) (:e <) (:e natp))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-either-cache-bank-has-observed-ports-for-the-plane-inputs
  (let ((paths (s03-cache-core-control-paths prefix)))
    (and (s03-known-measured-paths-p paths *s03-work-probe-equations*)
         (equal (append (s03-measured-paths paths pre) (list (cadr old)))
                (s03-cache-plane-bus-observations prefix pre old))))
  :hints (("Goal"
           :cases ((s03-cache-plane-is-key-p prefix))
           :in-theory (e/d ((:e s03-known-measured-paths-p) s03-cache-plane-bus-observations
                            s03-cache-core-control-paths s03-measured-paths s03-pre-head-cache-controls
                            s03-head-contact s260-port-values s260-array-port-paths s260-array-fields
                            s260-child-paths take)
                           (svex-env-lookup))
           :do-not-induct t))))

(local (defthmd s03-the-cache-bus-input-expressions-read-the-observed-controls-and-result
  (b* (((mv & pre &) (s03-work-edge env))
       (old (svexlist-eval (s03-cache-plane-saved-equations prefix) env)))
    (implies (member-equal prefix (s260-cache-planes))
      (equal (svexlist-eval (s03-cache-plane-bus-input-equations prefix) env)
             (s03-cache-plane-bus-observations prefix pre old))))
  :hints (("Goal"
           :use (s03-the-physical-plane-input-projections-evaluate-to-the-bus-and-prior-state
                 (:instance s03-either-cache-bank-has-observed-ports-for-the-plane-inputs
                            (pre (mv-nth 1 (s03-work-edge env)))
                            (old (svexlist-eval (s03-cache-plane-saved-equations prefix) env)))
                 (:instance s03-work-low-equations-denote-the-expanded-pre-probes
                            (paths (s03-cache-core-control-paths prefix))))
           :in-theory (theory 'minimal-theory)
           :do-not-induct t))))

(defthm stories260k-fit03-the-configured-cache-plane-receives-the-measured-core-controls-and-result
  (b* ((env (s03-source-edge-environment prior pins (s260-source-configuration)))
       ((mv & pre &) (s03-work-edge env))
       (old (svexlist-eval (s03-cache-plane-saved-equations prefix) env))
       (driven (svexlist-eval (s03-cache-plane-bus-recipe prefix)
                 (pairlis$ *s03-cache-plane-bus-keys* (s03-cache-plane-bus-observations prefix pre old)))))
    (implies (member-equal prefix (s260-cache-planes))
      (equal (svexlist-eval (s03-cache-plane-input-equations prefix) env)
             (append (take 5 driven) (list (cadr old) (car old))))))
  :hints (("Goal"
           :use (s03-the-physical-cache-plane-edge-has-the-released-memory-modes
                 (:instance s03-the-physical-plane-input-projections-evaluate-to-the-bus-and-prior-state
                            (env (s03-source-edge-environment prior pins (s260-source-configuration))))
                 (:instance s03-the-cache-bus-input-expressions-read-the-observed-controls-and-result
                            (env (s03-source-edge-environment prior pins (s260-source-configuration))))
                 (:instance stories260k-fit03-the-cache-plane-port-wiring-selects-the-address-half-and-result-bit
                            (env (s03-source-edge-environment prior pins (s260-source-configuration)))))
           :in-theory (theory 'minimal-theory)
           :do-not-induct t))
  :rule-classes nil)

(defthm stories260k-fit03-the-configured-cache-clock-updates-saved-plane-state-from-the-core-bus
  (b* ((env (s03-source-edge-environment prior pins (s260-source-configuration)))
       ((mv & pre &) (s03-work-edge env))
       ((mv next & &) (s03-configured-source-edge prior pins (s260-source-configuration)))
       (old (s03-cache-plane-saved-words prefix prior))
       (driven (svexlist-eval (s03-cache-plane-bus-recipe prefix)
                 (pairlis$ *s03-cache-plane-bus-keys* (s03-cache-plane-bus-observations prefix pre old)))))
    (implies (member-equal prefix (s260-cache-planes))
      (equal (s03-cache-plane-saved-words prefix next)
             (s260-plane-values (append (take 5 driven) (list (cadr old) (car old)))))))
  :hints (("Goal"
           :use (s03-the-physical-cache-plane-edge-has-the-released-memory-modes
                 stories260k-fit03-the-configured-cache-plane-receives-the-measured-core-controls-and-result
                 (:instance stories260k-fit03-cache-plane-memory-and-output-observe-the-old-and-new-saved-state
                            (common (s260-source-configuration)))
                 (:instance stories260k-fit03-the-actual-configured-cache-plane-clock-follows-the-reference-read-and-write-equations
                            (env (s03-source-edge-environment prior pins (s260-source-configuration)))))
           :in-theory (theory 'minimal-theory)
           :do-not-induct t))
  :rule-classes nil)
