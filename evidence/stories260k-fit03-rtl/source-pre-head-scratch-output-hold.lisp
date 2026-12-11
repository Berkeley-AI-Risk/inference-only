(in-package "SV")
(include-book "source-pre-head-scratch-cursor"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-scratch-reference-addresses"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(defund s03-ordinary-array-output-path (row)
  (cons "core" (str::cat (car row) "_q")))

(local (defun s03-ordinary-array-output-paths-are-saved-p (rows)
  (if (endp rows) t
    (and (s03-contact-saved-state-check-p (list (s03-ordinary-array-output-path (car rows))))
         (s03-ordinary-array-output-paths-are-saved-p (cdr rows))))))

(local (defthmd s03-all-fourteen-ordinary-output-ports-are-checked-saved-contacts
  (s03-ordinary-array-output-paths-are-saved-p *s260-local-arrays*)
  :hints (("Goal"
           :in-theory (union-theories '((:e s03-ordinary-array-output-paths-are-saved-p))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-each-listed-ordinary-output-port-is-a-checked-saved-contact
  (implies (and (member-equal row rows) (s03-ordinary-array-output-paths-are-saved-p rows))
    (s03-contact-saved-state-check-p (list (s03-ordinary-array-output-path row))))
  :hints (("Goal"
           :induct (s03-ordinary-array-output-paths-are-saved-p rows)
           :in-theory (union-theories '(s03-ordinary-array-output-paths-are-saved-p member-equal endp)
                                      (theory 'minimal-theory))))))

(defthmd s03-the-output-is-the-same-saved-contact-after-one-edge-and-before-the-next
  (b* (((mv next & post) (s03-work-edge (s03-source-edge-environment prior pin common)))
       ((mv & pre &) (s03-work-edge (s03-source-edge-environment next following-pin common)))
       (key (s260-array-q-key (car row))))
    (implies (member-equal row *s260-local-arrays*)
      (equal (svex-env-lookup key pre) (svex-env-lookup key post))))
  :hints (("Goal"
           :use (s03-all-fourteen-ordinary-output-ports-are-checked-saved-contacts
                 (:instance s03-each-listed-ordinary-output-port-is-a-checked-saved-contact
                            (rows *s260-local-arrays*))
                 (:instance s03-a-checked-contact-projection-reads-prior-and-next-saved-state
                            (paths (list (s03-ordinary-array-output-path row))) (pins pin))
                 (:instance s03-a-checked-contact-projection-reads-prior-and-next-saved-state
                            (paths (list (s03-ordinary-array-output-path row))) (pins following-pin)
                            (prior (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior pin common))))))
           :in-theory (union-theories '(s03-ordinary-array-output-path s260-array-q-key s03-measured-paths
                                        car-cons cdr-cons)
                                      (theory 'minimal-theory))
           :do-not-induct t)))

(local (defthmd s03-the-input-port-vector-starts-with-the-physical-array-output
  (equal (car (s260-port-values (s260-array-port-paths name) pre))
         (svex-env-lookup (s260-array-q-key name) pre))
  :hints (("Goal" :in-theory (e/d (s260-port-values s260-array-port-paths s260-array-fields
                                   s260-array-q-key s260-child-paths)
                                 (svex-env-lookup))))))

(local (defthmd s03-a-defined-ordinary-output-does-not-change-when-cropped-to-its-own-width
  (implies (unsigned-byte-p width value)
    (equal (4vec-zero-ext width value) value))
  :hints (("Goal" :in-theory (enable 4vec-zero-ext 4vec-concat 4vec->upper 4vec->lower
                                     4vec 2vec-p 2vec->val bitops::loghead-identity)))))

(local (defthmd s03-the-wait-clock-array-addresses-use-the-saved-live-cursor
  (let ((pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pin common)))))
    (implies (equal (s03-pre-head-saved-cursor prior) (list 1 0 pc 1 i j k ell pos limit))
      (equal (s03-pre-head-address-bindings pre)
             (s03-reference-scratch-address-environment pc i j k ell pos
               (s03-head-contact "token_operand" pre) (s03-head-contact "arg0" pre)))))
  :hints (("Goal"
           :use ((:instance s03-the-full-core-cursor-ports-read-the-saved-state-before-and-after-the-edge (pins pin)))
           :in-theory (e/d (s03-pre-head-address-bindings s03-reference-scratch-address-environment
                            s03-measured-paths s03-head-contact (:e s260-address-input-paths))
                           (svex-env-lookup s03-work-edge s03-source-edge-environment mv-nth))
           :do-not-induct t))))

(local (defthmd s03-each-ordinary-bank-selects-a-listed-array-with-a-positive-depth
  (let ((row (s03-ordinary-reference-bank-row bank)))
    (implies row
      (and (member-equal row *s260-local-arrays*) (< 0 (caddr row)))))
  :hints (("Goal" :in-theory (enable s03-ordinary-reference-bank-row assoc-equal member-equal)))))

(defthm stories260k-fit03-the-released-pre-head-wait-clock-carries-every-defined-ordinary-fetch-word-to-issue
  (b* (((mv next pre post) (s03-work-edge (s03-source-edge-environment prior wait-pin common)))
       ((mv & issue &) (s03-work-edge (s03-source-edge-environment next issue-pin common)))
       (cursor (list 1 0 pc 1 i j k ell pos limit))
       (row (s03-ordinary-reference-bank-row bank))
       (key (s260-array-q-key (car row)))
       (word (svex-env-lookup key pre)))
    (implies (and row (s14-progress-domain cursor) (equal (s03-pre-head-saved-cursor prior) cursor)
                  (natp pc) (< pc 98) (equal (car wait-pin) 1) (equal (s03-head-contact "cancel" pre) 0)
                  (unsigned-byte-p (cadr row) word))
      (and (equal (svex-env-lookup key post) word)
           (equal (svex-env-lookup key issue) word))))
  :hints (("Goal"
           :use ((:instance s03-the-output-is-the-same-saved-contact-after-one-edge-and-before-the-next
                            (row (s03-ordinary-reference-bank-row bank)) (pin wait-pin) (following-pin issue-pin))
                 (:instance s03-the-wait-clock-array-addresses-use-the-saved-live-cursor (pin wait-pin))
                 s03-each-ordinary-bank-selects-a-listed-array-with-a-positive-depth
                 (:instance s03-the-input-port-vector-starts-with-the-physical-array-output
                            (name (car (s03-ordinary-reference-bank-row bank)))
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior wait-pin common)))))
                 (:instance stories260k-fit03-the-canonical-live-pre-head-clock-determines-each-physical-scratch-read-and-write
                            (row (s03-ordinary-reference-bank-row bank)) (pin wait-pin) (age 1) (probe 0))
                 (:instance stories260k-fit03-every-live-ordinary-scratch-port-addresses-its-reference-transaction-keys
                            (age 1) (live 1) (store 0)
                            (token (s03-head-contact "token_operand" (mv-nth 1 (s03-work-edge
                                     (s03-source-edge-environment prior wait-pin common)))))
                            (arg0 (s03-head-contact "arg0" (mv-nth 1 (s03-work-edge
                                    (s03-source-edge-environment prior wait-pin common)))))))
           :in-theory (union-theories '(s03-ordinary-scratch-controls-match-transaction-keys-p
                                        member-equal (:e equal) (:e zp)
                                        s03-a-defined-ordinary-output-does-not-change-when-cropped-to-its-own-width
                                        (:e equal) (:e <) (:e natp) (:e bitp))
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
