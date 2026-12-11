(in-package "SV")
(include-book "source-pre-head-observed-array-ports"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-scratch-invariant"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "std/lists/nth" :dir :system))
(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthmd s03-a-numbered-observation-vector-entry-is-its-physical-pin
  (implies (< (nfix index) (len paths))
    (equal (nth index (s260-port-values paths sample))
           (s260-pin (nth index paths) sample)))
  :hints (("Goal" :induct (nth index paths)
           :in-theory (e/d (nth s260-port-values s260-pin len)
                           (svex-env-lookup))))))

(local (defthmd s03-the-ordinary-array-row-has-the-checked-port-layout-and-positive-depth
  (let ((row (s03-ordinary-reference-bank-row bank)))
    (implies row
      (and (member-equal row *s260-local-arrays*)
           (equal (len (s260-array-port-paths (car row))) 6)
           (equal (car (s260-array-port-paths (car row)))
                  (cons "core" (cadr (assoc-equal bank *s14-operand-ports*))))
           (posp (caddr row)))))
  :hints (("Goal"
           :in-theory (e/d (s03-ordinary-reference-bank-row assoc-equal member-equal
                            (:e s260-array-port-paths) (:e len) car-cons cdr-cons
                            (:e equal) (:e posp))
                           (svex-env-lookup))
           :do-not-induct t))))

(local (defthmd s03-the-selected-control-list-begins-with-the-two-read-ports
  (implies (equal (take 4 (cdr pins)) controls)
    (and (equal (nth 1 pins) (car controls))
         (equal (nth 2 pins) (cadr controls))))
  :hints (("Goal"
           :use ((:instance acl2::nth-of-take (acl2::i 0) (acl2::n 4) (acl2::l (cdr pins)))
                 (:instance acl2::nth-of-take (acl2::i 1) (acl2::n 4) (acl2::l (cdr pins))))
           :in-theory (enable nth)
           :do-not-induct t))))

(defthmd s03-the-actual-array-read-probes-project-the-fitted-enable-address-and-captured-word
  (b* ((env (s03-source-edge-environment prior pin (s260-source-configuration)))
       ((mv & pre post) (s03-work-edge env))
       ((mv observed-pre observed-post) (s03-core-effect-probe-pair env pre post))
       (row (s03-ordinary-reference-bank-row bank))
       (cursor (list 1 0 pc 0 i j k ell pos limit))
       (model (assoc-equal bank *s14-model-banks*))
       (operand (assoc-equal bank *s14-operand-ports*))
       (addresses (assoc-equal bank *s14-bank-address-ports*))
       (controls (s03-pre-head-ordinary-scratch-controls row pc 0 1 0 (s03-pre-head-address-bindings pre))))
    (implies (and row (s14-progress-domain cursor) (equal (s03-pre-head-saved-cursor prior) cursor)
                  (natp pc) (< pc 98) (equal (car pin) 1) (equal (s03-head-contact "cancel" pre) 0))
      (and (equal (s260-core-pin (cadr model) observed-pre) (car controls))
           (equal (s260-core-pin (cadr addresses) observed-pre) (cadr controls))
           (equal (s260-core-pin (cadr operand) observed-post)
                  (svex-env-lookup (s260-array-q-key (car row)) post)))))
  :hints (("Goal"
           :use (s03-the-ordinary-array-row-has-the-checked-port-layout-and-positive-depth
                 s03-the-fourteen-ordinary-bank-rows-use-their-exact-observer-fields
                 (:instance s03-the-measured-ordinary-scratch-row-is-typed-on-every-released-live-pre-head-clock
                            (row (s03-ordinary-reference-bank-row bank))
                            (age 0) (common (s260-source-configuration)))
                 (:instance s03-the-measured-ordinary-array-uses-the-read-write-strobes-and-addresses-of-its-reference-row
                            (row (s03-ordinary-reference-bank-row bank))
                            (age 0) (live 1) (store 0) (env (s03-source-edge-environment prior pin (s260-source-configuration))))
                 (:instance s03-the-observed-ordinary-array-control-and-data-ports-are-the-original-work-ports
                            (env (s03-source-edge-environment prior pin (s260-source-configuration))))
                 (:instance s03-the-selected-control-list-begins-with-the-two-read-ports
                            (pins (s260-port-values (s260-array-port-paths (car (s03-ordinary-reference-bank-row bank)))
                                    (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pin (s260-source-configuration))))))
                            (controls (s03-pre-head-ordinary-scratch-controls (s03-ordinary-reference-bank-row bank)
                                       pc 0 1 0 (s03-pre-head-address-bindings
                                                  (mv-nth 1 (s03-work-edge (s03-source-edge-environment
                                                                prior pin (s260-source-configuration))))))))
                 (:instance s03-a-numbered-observation-vector-entry-is-its-physical-pin
                            (index 1) (paths (s260-array-port-paths (car (s03-ordinary-reference-bank-row bank))))
                            (sample (mv-nth 0 (s03-core-effect-probe-pair
                                      (s03-source-edge-environment prior pin (s260-source-configuration))
                                      (mv-nth 1 (s03-work-edge (s03-source-edge-environment
                                                      prior pin (s260-source-configuration))))
                                      (mv-nth 2 (s03-work-edge (s03-source-edge-environment
                                                      prior pin (s260-source-configuration))))))))
                 (:instance s03-a-numbered-observation-vector-entry-is-its-physical-pin
                            (index 2) (paths (s260-array-port-paths (car (s03-ordinary-reference-bank-row bank))))
                            (sample (mv-nth 0 (s03-core-effect-probe-pair
                                      (s03-source-edge-environment prior pin (s260-source-configuration))
                                      (mv-nth 1 (s03-work-edge (s03-source-edge-environment
                                                      prior pin (s260-source-configuration))))
                                      (mv-nth 2 (s03-work-edge (s03-source-edge-environment
                                                      prior pin (s260-source-configuration))))))))
                 (:instance s03-a-numbered-observation-vector-entry-is-its-physical-pin
                            (index 0) (paths (s260-array-port-paths (car (s03-ordinary-reference-bank-row bank))))
                            (sample (mv-nth 1 (s03-core-effect-probe-pair
                                      (s03-source-edge-environment prior pin (s260-source-configuration))
                                      (mv-nth 1 (s03-work-edge (s03-source-edge-environment
                                                      prior pin (s260-source-configuration))))
                                      (mv-nth 2 (s03-work-edge (s03-source-edge-environment
                                                      prior pin (s260-source-configuration))))))))
                 (:instance s03-a-numbered-observation-vector-entry-is-its-physical-pin
                            (index 0) (paths (s260-array-port-paths (car (s03-ordinary-reference-bank-row bank))))
                            (sample (mv-nth 2 (s03-work-edge (s03-source-edge-environment
                                                      prior pin (s260-source-configuration)))))))
           :in-theory (set-difference-theories
                        (union-theories '(s260-core-pin s260-pin nth member-equal car-cons cdr-cons
                                          (:e bitp) (:e nfix) (:e zp) (:e <) (:e equal) (:e binary-+))
                                        (theory 'minimal-theory))
                        '(mv-nth))
           :do-not '(preprocess)
           :do-not-induct t)))
