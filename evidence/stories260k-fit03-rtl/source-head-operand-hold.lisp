(in-package "SV")
(include-book "source-head-fetch-slot"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthmd s03-the-age-one-head-memory-ports-disable-both-reads-and-both-writes
  (implies (equal (s03-measured-paths *s03-head-memory-control-paths* pre)
                  (s03-described-head-memory-ports 99 1 row col 1 0))
    (and (equal (cadr (s260-port-values (s260-array-port-paths "logit") pre)) 0)
         (equal (cadddr (s260-port-values (s260-array-port-paths "logit") pre)) 0)
         (equal (cadr (s260-port-values (s260-array-port-paths "n") pre)) 0)
         (equal (cadddr (s260-port-values (s260-array-port-paths "n") pre)) 0)))
  :hints (("Goal" :in-theory (enable s03-measured-paths s260-port-values s03-described-head-memory-ports
                                     s260-array-port-paths s260-array-fields s260-child-paths)))))

(local (defthmd s03-the-previous-operands-match-the-three-actual-data-port-contacts
  (implies (equal (s03-measured-paths *s03-head-mac-saved-paths* pre) regs)
    (and (equal (car (s260-port-values (s260-array-port-paths "logit") pre)) (nth 0 regs))
         (equal (car (s260-port-values (s260-array-port-paths "n") pre)) (nth 2 regs))
         (equal (caddr (s03-measured-paths *s03-weight-read-physical-paths* pre)) (nth 1 regs))))
  :hints (("Goal" :in-theory (enable s03-measured-paths s260-port-values
                                     s260-array-port-paths s260-array-fields s260-child-paths nth)))))

(local (defthmd s03-the-current-head-operand-widths-make-the-hold-crops-identities
  (implies (and (unsigned-byte-p 40 dot) (unsigned-byte-p 10 weight) (unsigned-byte-p 16 activation))
    (and (equal (4vec-zero-ext 40 dot) dot)
         (equal (4vec-zero-ext 10 weight) weight)
         (equal (4vec-zero-ext 16 activation) activation)))
  :hints (("Goal" :in-theory (enable 4vec-zero-ext 4vec-concat 4vec->upper 4vec->lower 4vec
                                     2vec-p 2vec->val acl2::loghead-identity)))))

(local (defthmd s03-the-no-read-weight-edge-holds-its-defined-previous-coefficient
  (b* (((mv & pre post) (s03-work-edge env))
       ((list en & &) (s03-measured-paths *s03-weight-read-physical-paths* pre)))
    (implies (and (equal en 0) (unsigned-byte-p 10 (s03-head-contact "weight_q" pre)))
      (equal (s03-head-contact "weight_q" post) (s03-head-contact "weight_q" pre))))
  :hints (("Goal"
           :use (s03-fit03-physical-weight-pre-read-selects-the-source-image
                 (:instance s03-the-current-head-operand-widths-make-the-hold-crops-identities
                            (dot 0) (activation 0)
                            (weight (s03-head-contact "weight_q" (mv-nth 1 (s03-work-edge env)))))
                 (:instance s260-weight-read-or-hold
                            (en 0) (m (svex-env-lookup *s03-weight-rom-port* env))
                            (a (svex-env-lookup (make-svar :name '("core" . "weight_addr")) (mv-nth 1 (s03-work-edge env))))
                            (old (s03-head-contact "weight_q" (mv-nth 1 (s03-work-edge env))))))
           :in-theory (union-theories '(s03-weight-clock-values s03-measured-paths s03-head-contact
                                        s03-the-current-head-operand-widths-make-the-hold-crops-identities
                                        4vec-p-of-svex-env-lookup (:e svar) (:e bitp) (:e pairlis$) (:e unsigned-byte-p)
                                        car-cons cdr-cons cons-equal)
                                      (theory 'minimal-theory))))))

(defthm stories260k-fit03-a-released-age-one-head-clock-holds-all-three-fetched-operands-until-issue
  (b* ((env (s03-source-edge-environment prior pins common))
       ((mv next pre &) (s03-work-edge env))
       (before (s03-physical-head-mac-registers prior))
       (after (s03-physical-head-mac-registers next)))
    (implies (and (s03-released-tied-logit-clock-p pre 1 row col)
                  (unsigned-byte-p 40 (nth 0 before)) (unsigned-byte-p 10 (nth 1 before))
                  (unsigned-byte-p 16 (nth 2 before)))
      (equal (list (nth 0 after) (nth 1 after) (nth 2 after))
             (list (nth 0 before) (nth 1 before) (nth 2 before)))))
  :hints (("Goal"
           :use (stories260k-fit03-the-head-mac-inputs-and-intermediates-are-the-physical-saved-registers-around-each-edge
                 (:instance s03-the-age-one-head-memory-ports-disable-both-reads-and-both-writes
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                 (:instance s03-a-released-tied-logit-slot-reads-its-coefficient-only-at-age-zero
                            (env (s03-source-edge-environment prior pins common)) (age 1))
                 (:instance s03-the-physical-head-scratch-ports-follow-the-released-slot-coordinate
                            (env (s03-source-edge-environment prior pins common)) (pc 99) (age 1) (column col))
                 (:instance s03-the-previous-operands-match-the-three-actual-data-port-contacts
                            (regs (s03-physical-head-mac-registers prior))
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                 (:instance s03-the-no-read-weight-edge-holds-its-defined-previous-coefficient
                            (env (s03-source-edge-environment prior pins common)))
                 (:instance s03-the-current-head-operand-widths-make-the-hold-crops-identities
                            (dot (nth 0 (s03-physical-head-mac-registers prior)))
                            (weight (nth 1 (s03-physical-head-mac-registers prior)))
                            (activation (nth 2 (s03-physical-head-mac-registers prior))))
                 (:instance stories260k-fit03-an-observed-scratch-clock-reads-the-old-word-and-preserves-unwritten-rows
                            (row '("logit" 40 512 9)) (probe 0)
                            (env (s03-source-edge-environment prior pins common)))
                 (:instance stories260k-fit03-an-observed-scratch-clock-reads-the-old-word-and-preserves-unwritten-rows
                            (row '("n" 16 64 6)) (probe 0)
                            (env (s03-source-edge-environment prior pins common))))
           :in-theory (union-theories '(s03-released-tied-logit-clock-p s03-head-contact s03-measured-paths nth
                                        (:e s260-array-q-key) (:e svar) (:e bitp) (:e natp)
                                        (:e member-equal) (:e equal) (:e <) (:e zp)
                                        car-cons cdr-cons cons-equal)
                                      (theory 'minimal-theory))))
  :rule-classes nil)
