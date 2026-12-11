(in-package "SV")
(include-book "source-pre-head-scratch-bounds"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-execution-ports"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-scratch-access-strobes-use-the-measured-live-cursor-and-retirement-bit
  (implies (equal (s03-measured-paths *s03-head-memory-control-input-paths* pre) (list pc age i j live retire))
    (equal (s03-measured-paths *s03-pre-head-bank-strobe-input-paths* pre) (list pc age live retire)))
  :hints (("Goal" :in-theory (e/d (s03-measured-paths) (svex-env-lookup))))))

(local (defthmd s03-the-scratch-address-inputs-are-the-actual-saved-cursor-and-two-irrelevant-data-words
  (implies (equal (s03-measured-paths *s03-pre-head-saved-cursor-paths* pre)
                  (list busy fault pc age i j k ell pos limit))
    (equal (s03-pre-head-address-bindings pre)
           (s03-reference-scratch-address-environment
            pc i j k ell pos (s03-head-contact "token_operand" pre) (s03-head-contact "arg0" pre))))
  :hints (("Goal"
           :in-theory (e/d (s03-pre-head-address-bindings s03-reference-scratch-address-environment
                            s03-measured-paths s03-head-contact (:e s260-address-input-paths))
                           (svex-env-lookup))))))

(defthmd s03-the-measured-ordinary-scratch-row-is-typed-on-every-released-live-pre-head-clock
  (b* (((mv & pre &) (s03-work-edge (s03-source-edge-environment prior pin common)))
       (cursor (list 1 0 pc age i j k ell pos limit))
       (op (car (s14-progress-decode pc pos)))
       (retire (if (equal age (if (member-equal op '(9 11)) 127 7)) 1 0)))
    (implies (and (member-equal row *s260-local-arrays*) (s14-progress-domain cursor)
                  (equal (s03-pre-head-saved-cursor prior) cursor) (natp pc) (< pc 98)
                  (equal (car pin) 1) (equal (s03-head-contact "cancel" pre) 0))
      (and (unsigned-byte-p 7 age)
           (equal (s03-head-contact "pc" pre) pc)
           (equal (s03-measured-paths *s03-pre-head-bank-strobe-input-paths* pre) (list pc age 1 retire))
           (s03-ordinary-scratch-controls-fit-p row
             (s03-pre-head-ordinary-scratch-controls row pc age 1 retire (s03-pre-head-address-bindings pre))))))
  :hints (("Goal"
           :use (stories260k-fit03-every-released-live-pre-head-clock-exposes-its-decoded-operation-and-actual-execution-contacts
                 (:instance s03-the-full-core-cursor-ports-read-the-saved-state-before-and-after-the-edge (pins pin))
                 (:instance s03-the-scratch-address-inputs-are-the-actual-saved-cursor-and-two-irrelevant-data-words
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pin common))))
                            (busy 1) (fault 0))
                 (:instance s03-scratch-access-strobes-use-the-measured-live-cursor-and-retirement-bit
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pin common))))
                            (live 1) (retire (if (equal age (if (member-equal (car (s14-progress-decode pc pos)) '(9 11)) 127 7)) 1 0)))
                 (:instance stories260k-fit03-a-legal-pre-head-cursor-bounds-every-active-ordinary-scratch-address
                            (live 1)
                            (store (if (equal age (if (member-equal (car (s14-progress-decode pc pos)) '(9 11)) 127 7)) 1 0))
                            (token (s03-head-contact "token_operand" (mv-nth 1 (s03-work-edge
                                                       (s03-source-edge-environment prior pin common)))))
                            (arg0 (s03-head-contact "arg0" (mv-nth 1 (s03-work-edge
                                              (s03-source-edge-environment prior pin common)))))))
           :in-theory (union-theories '((:e bitp) (:e equal) car-cons cdr-cons) (theory 'minimal-theory))
           :do-not-induct t)))

(defthm stories260k-fit03-the-canonical-live-pre-head-clock-determines-each-physical-scratch-read-and-write
  (b* (((list name width depth &) row)
       ((mv next pre post) (s03-work-edge (s03-source-edge-environment prior pin common)))
       (cursor (list 1 0 pc age i j k ell pos limit))
       (op (car (s14-progress-decode pc pos)))
       (retire (if (equal age (if (member-equal op '(9 11)) 127 7)) 1 0))
       ((list readp read-address writep write-address)
        (s03-pre-head-ordinary-scratch-controls row pc age 1 retire (s03-pre-head-address-bindings pre)))
       ((list q & & & & data) (s260-port-values (s260-array-port-paths name) pre)))
    (implies (and (member-equal row *s260-local-arrays*) (s14-progress-domain cursor)
                  (equal (s03-pre-head-saved-cursor prior) cursor) (natp pc) (< pc 98)
                  (equal (car pin) 1) (equal (s03-head-contact "cancel" pre) 0)
                  (natp probe) (< probe depth))
      (and (equal (s03-saved-ordinary-scratch-word row probe next)
                  (if (and (equal writep 1) (equal probe write-address))
                      (4vec-zero-ext width data)
                    (s03-saved-ordinary-scratch-word row probe prior)))
           (equal (svex-env-lookup (s260-array-q-key name) post)
                  (if (equal readp 1) (s03-saved-ordinary-scratch-word row read-address prior)
                    (4vec-zero-ext width q))))))
  :hints (("Goal"
           :use (s03-the-measured-ordinary-scratch-row-is-typed-on-every-released-live-pre-head-clock
                 (:instance stories260k-fit03-each-of-the-fourteen-ordinary-scratch-arrays-follows-its-checked-pre-head-read-write-row
                            (pins pin) (live 1)
                            (store (if (equal age (if (member-equal (car (s14-progress-decode pc pos)) '(9 11)) 127 7)) 1 0))))
           :in-theory (union-theories '(s03-ordinary-scratch-controls-fit-p (:e bitp) (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
