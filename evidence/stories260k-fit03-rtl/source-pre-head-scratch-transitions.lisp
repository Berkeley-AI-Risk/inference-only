(in-package "SV")
(include-book "source-pre-head-bank-strobes"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-address-ports"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-scratch-memory"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-saved-environment"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "std/lists/nth" :dir :system))

(defund s03-saved-ordinary-scratch-word (row probe saved)
  (b* (((list name width depth &) row))
    (s260-memory-word width depth probe (svex-env-lookup (s260-array-memory-key name) saved))))

(defun s03-field-of-ordered-observation (path paths values)
  (if (endp paths) nil
    (if (equal path (car paths)) (car values)
      (s03-field-of-ordered-observation path (cdr paths) (cdr values)))))

(defund s03-pre-head-ordinary-scratch-controls (row pc age live store address-bindings)
  (b* (((list & read-enable read-address write-enable write-address &)
        (s260-array-port-paths (car row)))
       (strobes (take *s03-pre-head-bank-strobe-count*
                      (s260-real-bank-flags *s14-model-banks* (s14-contract-flags pc age live store))))
       (paths (s03-pre-head-measured-address-paths))
       (addresses (svexlist-eval (s03-pre-head-reference-address-words pc) address-bindings)))
    (list (s03-field-of-ordered-observation read-enable *s03-pre-head-bank-strobe-paths* strobes)
          (s03-field-of-ordered-observation read-address paths addresses)
          (s03-field-of-ordered-observation write-enable *s03-pre-head-bank-strobe-paths* strobes)
          (s03-field-of-ordered-observation write-address paths addresses))))

(local (defthmd s03-selecting-a-named-field-from-the-measured-vector-reads-that-contact
  (implies (member-equal path paths)
    (equal (s03-field-of-ordered-observation path paths (s03-measured-paths paths pre))
           (svex-env-lookup (make-svar :name path) pre)))
  :hints (("Goal" :induct (s03-measured-paths paths pre)
           :in-theory (e/d (s03-field-of-ordered-observation s03-measured-paths member-equal) (svex-env-lookup))))))

(local (defund s03-ordinary-array-enable-and-address-paths-covered-p (row)
  (b* (((list & read-enable read-address write-enable write-address &)
        (s260-array-port-paths (car row))))
    (and (member-equal read-enable *s03-pre-head-bank-strobe-paths*)
         (member-equal read-address (s03-pre-head-measured-address-paths))
         (member-equal write-enable *s03-pre-head-bank-strobe-paths*)
         (member-equal write-address (s03-pre-head-measured-address-paths))))))

(local (defun s03-all-ordinary-array-paths-covered-p (rows)
  (if (endp rows) t
    (and (s03-ordinary-array-enable-and-address-paths-covered-p (car rows))
         (s03-all-ordinary-array-paths-covered-p (cdr rows))))))

(local (defthmd s03-a-listed-array-has-the-checked-coverage-property
  (implies (and (s03-all-ordinary-array-paths-covered-p rows) (member-equal row rows))
    (s03-ordinary-array-enable-and-address-paths-covered-p row))
  :hints (("Goal" :induct (s03-all-ordinary-array-paths-covered-p rows)
           :in-theory (union-theories '(s03-all-ordinary-array-paths-covered-p member-equal)
                                      (theory 'minimal-theory))))))

(local (defthm s03-checked-coverage-for-every-listed-ordinary-array
  (implies (member-equal row *s260-local-arrays*)
    (s03-ordinary-array-enable-and-address-paths-covered-p row))
  :hints (("Goal"
           :use ((:instance s03-a-listed-array-has-the-checked-coverage-property (rows *s260-local-arrays*)))
           :in-theory (union-theories '((:e s03-all-ordinary-array-paths-covered-p))
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil))

(local (defthmd s03-the-ordinary-array-port-vector-follows-the-same-measured-path-lookup
  (equal (s260-port-values paths pre) (s03-measured-paths paths pre))
  :hints (("Goal" :induct (s03-measured-paths paths pre)
           :in-theory (e/d (s260-port-values s03-measured-paths) (svex-env-lookup))))))

(local (defthmd s03-an-ordinary-physical-port-vector-selects-its-four-control-paths
  (b* ((paths (s260-array-port-paths (car row)))
       ((list & re ra we wa &) paths))
    (equal (take 4 (cdr (s260-port-values paths pre)))
           (list (svex-env-lookup (make-svar :name re) pre)
                 (svex-env-lookup (make-svar :name ra) pre)
                 (svex-env-lookup (make-svar :name we) pre)
                 (svex-env-lookup (make-svar :name wa) pre))))
  :hints (("Goal"
           :use ((:instance s03-the-ordinary-array-port-vector-follows-the-same-measured-path-lookup
                            (paths (s260-array-port-paths (car row)))))
           :in-theory (union-theories '(s03-measured-paths take nth car-cons cdr-cons
                                        s260-array-port-paths s260-array-fields s260-child-paths
                                        (:e svar) (:e zp) (:e binary-+) (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defthmd s03-the-measured-ordinary-array-uses-the-read-write-strobes-and-addresses-of-its-reference-row
  (b* ((pre (mv-nth 1 (s03-work-edge env))))
    (implies (and (member-equal row *s260-local-arrays*) (natp pc) (< pc 98) (unsigned-byte-p 7 age)
                  (bitp live) (bitp store) (equal (s03-head-contact "pc" pre) pc)
                  (equal (s03-measured-paths *s03-pre-head-bank-strobe-input-paths* pre) (list pc age live store)))
      (equal (take 4 (cdr (s260-port-values (s260-array-port-paths (car row)) pre)))
             (s03-pre-head-ordinary-scratch-controls row pc age live store (s03-pre-head-address-bindings pre)))))
  :hints (("Goal"
           :use (s03-checked-coverage-for-every-listed-ordinary-array
                 stories260k-fit03-the-measured-pre-head-memory-strobes-are-the-reference-instructions-read-and-write-flags
                 stories260k-fit03-the-pre-head-weight-tape-and-scratch-addresses-implement-the-checked-reference-table
                 (:instance s03-an-ordinary-physical-port-vector-selects-its-four-control-paths (pre (mv-nth 1 (s03-work-edge env))))
                 (:instance s03-selecting-a-named-field-from-the-measured-vector-reads-that-contact
                            (pre (mv-nth 1 (s03-work-edge env))) (paths *s03-pre-head-bank-strobe-paths*)
                            (path (cadr (s260-array-port-paths (car row)))))
                 (:instance s03-selecting-a-named-field-from-the-measured-vector-reads-that-contact
                            (pre (mv-nth 1 (s03-work-edge env))) (paths (s03-pre-head-measured-address-paths))
                            (path (caddr (s260-array-port-paths (car row)))))
                 (:instance s03-selecting-a-named-field-from-the-measured-vector-reads-that-contact
                            (pre (mv-nth 1 (s03-work-edge env))) (paths *s03-pre-head-bank-strobe-paths*)
                            (path (cadddr (s260-array-port-paths (car row)))))
                 (:instance s03-selecting-a-named-field-from-the-measured-vector-reads-that-contact
                            (pre (mv-nth 1 (s03-work-edge env))) (paths (s03-pre-head-measured-address-paths))
                            (path (car (cddddr (s260-array-port-paths (car row)))))))
           :in-theory (union-theories '(s03-pre-head-ordinary-scratch-controls
                                        s03-ordinary-array-enable-and-address-paths-covered-p)
                                      (theory 'minimal-theory))
           :do-not-induct t)))

(local (defthmd s03-each-ordinary-array-key-is-a-declared-saved-service-delay
  (let* ((vars (svexlist-vars (list (svex-var (s260-array-memory-key (car row)))))))
    (implies (member-equal row *s260-local-arrays*)
      (and (equal (svarlist-fix vars) vars)
           (subsetp-equal vars (svarlist-fix (svex-alist-keys (car *s03-machine*))))
           (not (intersectp-equal vars (list* "rst_n" "uart_rx" *s03-fixed-config-keys*))))))
  :hints (("Goal"
           :in-theory (union-theories '(member-equal (:e s260-array-memory-key) (:e svexlist-vars)
                                        (:e svex-alist-keys) (:e svarlist-fix) (:e subsetp-equal)
                                        (:e intersectp-equal) (:e svex-var) (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-a-single-memory-variable-projection-evaluates-to-its-saved-word
  (equal (svexlist-eval (list (svex-var key)) env) (list (svex-env-lookup key env)))
  :hints (("Goal"
           :in-theory (e/d (svex-eval) (svex-env-lookup svex-var))))))

(local (defthmd s03-each-ordinary-configured-array-port-reads-its-array-from-the-previous-state
  (implies (member-equal row *s260-local-arrays*)
    (equal (svex-env-lookup (s260-array-memory-key (car row)) (s03-source-edge-environment prior pins common))
           (svex-env-lookup (s260-array-memory-key (car row)) prior)))
  :hints (("Goal"
           :use (s03-each-ordinary-array-key-is-a-declared-saved-service-delay
                 (:instance s03-projecting-only-saved-delays-is-independent-of-the-service-pins-and-model
                            (xs (list (svex-var (s260-array-memory-key (car row)))))))
           :in-theory (union-theories '(s03-a-single-memory-variable-projection-evaluates-to-its-saved-word cons-equal)
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-the-array-control-quadruple-projects-the-four-physical-port-words
  (implies (equal (take 4 (cdr ports)) controls)
    (and (equal (cadr ports) (car controls)) (equal (caddr ports) (cadr controls))
         (equal (cadddr ports) (caddr controls)) (equal (car (cddddr ports)) (cadddr controls))))
  :hints (("Goal"
           :use ((:instance acl2::nth-of-take (i 0) (n 4) (l (cdr ports)))
                 (:instance acl2::nth-of-take (i 1) (n 4) (l (cdr ports)))
                 (:instance acl2::nth-of-take (i 2) (n 4) (l (cdr ports)))
                 (:instance acl2::nth-of-take (i 3) (n 4) (l (cdr ports))))
           :in-theory (enable nth)
           :do-not-induct t))))

(defthm stories260k-fit03-each-of-the-fourteen-ordinary-scratch-arrays-follows-its-checked-pre-head-read-write-row
  (b* (((list name width depth abits) row)
       (env (s03-source-edge-environment prior pins common))
       ((mv next pre post) (s03-work-edge env))
       ((list q & & & & data) (s260-port-values (s260-array-port-paths name) pre))
       ((list re ra we wa) (s03-pre-head-ordinary-scratch-controls row pc age live store (s03-pre-head-address-bindings pre))))
    (implies (and (member-equal row *s260-local-arrays*) (natp pc) (< pc 98) (unsigned-byte-p 7 age)
                  (bitp live) (bitp store) (equal (s03-head-contact "pc" pre) pc)
                  (equal (s03-measured-paths *s03-pre-head-bank-strobe-input-paths* pre) (list pc age live store))
                  (bitp re) (bitp we) (natp probe) (< probe depth)
                  (implies (equal re 1) (and (unsigned-byte-p abits ra) (< ra depth)))
                  (implies (equal we 1) (and (unsigned-byte-p abits wa) (< wa depth))))
      (and (equal (s03-saved-ordinary-scratch-word row probe next)
                  (if (and (equal we 1) (equal probe wa)) (4vec-zero-ext width data)
                    (s03-saved-ordinary-scratch-word row probe prior)))
           (equal (svex-env-lookup (s260-array-q-key name) post)
                  (if (equal re 1) (s03-saved-ordinary-scratch-word row ra prior)
                    (4vec-zero-ext width q))))))
  :hints (("Goal"
           :use (s03-each-ordinary-configured-array-port-reads-its-array-from-the-previous-state
                 (:instance s03-the-measured-ordinary-array-uses-the-read-write-strobes-and-addresses-of-its-reference-row
                            (env (s03-source-edge-environment prior pins common)))
                 (:instance stories260k-fit03-an-observed-scratch-clock-reads-the-old-word-and-preserves-unwritten-rows
                            (env (s03-source-edge-environment prior pins common)))
                 (:instance s03-the-array-control-quadruple-projects-the-four-physical-port-words
                            (ports (s260-port-values (s260-array-port-paths (car row))
                                  (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                            (controls (s03-pre-head-ordinary-scratch-controls row pc age live store
                                        (s03-pre-head-address-bindings
                                         (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common))))))))
           :in-theory (union-theories '(s03-saved-ordinary-scratch-word car-cons cdr-cons
                                        (:e equal) (:e bitp))
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
