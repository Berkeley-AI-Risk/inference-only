(in-package "SV")
(include-book "source-pre-head-scalar-clock"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-core-observer-probes"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/sv/svex/alist-thms" :dir :system))
(local (include-book "centaur/sv/svex/env-ops" :dir :system))

(local (defthmd s03-a-scalar-bank-reads-the-corresponding-name-in-the-selected-word-list
  (let* ((row (s03-scalar-bank-row bank))
         (path (cons "core" (cadr (assoc-equal bank *s14-operand-ports*)))))
    (implies row
      (and (equal (s260-pin path sample)
                  (s03-selected-scalar-word bank (s03-measured-paths (s03-scalar-contacts nil) sample)))
           (not (member-equal (make-svar :name path)
                              (svex-alist-keys *s03-extra-core-effect-probe-equations*))))))
  :hints (("Goal"
           :in-theory (e/d (s03-scalar-bank-row s03-selected-scalar-word assoc-equal
                            s03-measured-paths s260-pin
                            (:e s03-scalar-contacts) (:e strip-cars) (:e position-equal)
                            (:e svex-alist-keys) (:e svar) nth member-equal)
                           (svex-env-lookup svex-alist-eval))
           :do-not-induct t))))

(local (defthmd s03-a-single-observed-pin-outside-the-overlay-keeps-its-sampled-data
  (implies (not (member-equal (make-svar :name path) (svex-alist-keys equations)))
    (equal (s260-pin path (append (svex-alist-eval equations env) sample))
           (s260-pin path sample)))
  :hints (("Goal"
           :in-theory (e/d (s260-pin svex-env-lookup-of-append svex-env-boundp-of-svex-alist-eval
                            svex-lookup acl2::alist-keys-member-hons-assoc-equal)
                           (svex-env-lookup svex-alist-eval svex-alist-keys))
           :do-not-induct t))))

(defthmd s03-the-scalar-observer-reads-the-actual-next-operand-latch
  (b* ((env (s03-source-edge-environment prior pins common))
       ((mv next pre post) (s03-work-edge env))
       ((mv & observed-post) (s03-core-effect-probe-pair env pre post))
       (operand (cadr (assoc-equal bank *s14-operand-ports*))))
    (implies (s03-scalar-bank-row bank)
      (equal (s260-core-pin operand observed-post)
             (s03-selected-scalar-word bank (s03-saved-scalar-words nil next)))))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-the-nine-scalar-registers-and-operand-latches-update-from-actual-source-ports
                            (storep nil))
                 (:instance s03-a-scalar-bank-reads-the-corresponding-name-in-the-selected-word-list
                            (sample (mv-nth 2 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                 (:instance s03-a-single-observed-pin-outside-the-overlay-keeps-its-sampled-data
                            (path (cons "core" (cadr (assoc-equal bank *s14-operand-ports*))))
                            (equations *s03-extra-core-effect-probe-equations*)
                            (env (s03-engine-rising-env (s03-source-edge-environment prior pins common)))
                            (sample (mv-nth 2 (s03-work-edge (s03-source-edge-environment prior pins common))))))
           :in-theory (set-difference-theories
                        (union-theories '(s03-core-effect-probe-pair s260-core-pin
                                          (:e booleanp) car-cons cdr-cons (:e zp))
                                        (theory 'minimal-theory))
                        '(mv-nth))
           :do-not '(preprocess)
           :do-not-induct t)))
