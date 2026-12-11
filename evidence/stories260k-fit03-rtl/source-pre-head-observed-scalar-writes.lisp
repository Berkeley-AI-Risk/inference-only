(in-package "SV")
(include-book "source-pre-head-scalar-clock"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-core-observer-probes"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/sv/svex/alist-thms" :dir :system))
(local (include-book "centaur/sv/svex/env-ops" :dir :system))
(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthmd s03-a-scalar-write-observer-reads-the-registered-bank-contact
  (let* ((row (s03-scalar-bank-row bank))
         (path (cons "core" (nth 3 (s03-scalar-bank-row bank)))))
    (implies row
      (and (equal (s260-pin path sample)
                  (s03-selected-scalar-word bank (s03-measured-paths (s03-scalar-contacts t) sample)))
           (not (member-equal (make-svar :name path)
                              (svex-alist-keys *s03-extra-core-effect-probe-equations*))))))
  :hints (("Goal"
           :in-theory (e/d (s03-scalar-bank-row s03-selected-scalar-word assoc-equal
                            s03-measured-paths s260-pin
                            (:e s03-scalar-contacts) (:e strip-cars) (:e position-equal)
                            (:e svex-alist-keys) (:e svar) nth member-equal)
                           (svex-env-lookup svex-alist-eval))
           :do-not-induct t))))

(local (defthmd s03-an-observer-pin-outside-the-overlay-keeps-its-sampled-scalar-write-word
  (implies (not (member-equal (make-svar :name path) (svex-alist-keys equations)))
    (equal (s260-pin path (append (svex-alist-eval equations env) sample))
           (s260-pin path sample)))
  :hints (("Goal"
           :in-theory (e/d (s260-pin svex-env-lookup-of-append svex-env-boundp-of-svex-alist-eval
                            svex-lookup acl2::alist-keys-member-hons-assoc-equal)
                           (svex-env-lookup svex-alist-eval svex-alist-keys))
           :do-not-induct t))))

(defthmd s03-the-scalar-write-observer-reads-the-actual-next-stored-register
  (b* ((env (s03-source-edge-environment prior pins common))
       ((mv next pre post) (s03-work-edge env))
       ((mv & observed-post) (s03-core-effect-probe-pair env pre post))
       (stored (nth 3 (s03-scalar-bank-row bank))))
    (implies (s03-scalar-bank-row bank)
      (equal (s260-core-pin stored observed-post)
             (s03-selected-scalar-word bank (s03-saved-scalar-words t next)))))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-the-nine-scalar-registers-and-operand-latches-update-from-actual-source-ports
                            (storep t))
                 (:instance s03-a-scalar-write-observer-reads-the-registered-bank-contact
                            (sample (mv-nth 2 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                 (:instance s03-an-observer-pin-outside-the-overlay-keeps-its-sampled-scalar-write-word
                            (path (cons "core" (nth 3 (s03-scalar-bank-row bank))))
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

(local (defun s03-check-scalar-retirement-masks-at (banks pc)
  (if (endp banks) t
    (and (equal (s260-scalar-write-gate (caar banks) pc 1)
                (if (eq (caar banks) (caadr (nth pc *s14-pc-insns*))) 1 0))
         (s03-check-scalar-retirement-masks-at (cdr banks) pc)))))

(local (defun s03-check-all-pre-head-scalar-retirement-masks (count)
  (if (zp count) t
    (and (s03-check-scalar-retirement-masks-at *s14-scalar-bank-list* (1- count))
         (s03-check-all-pre-head-scalar-retirement-masks (1- count))))))

(local (defthmd s03-checking-the-retirement-masks-includes-every-smaller-instruction
  (implies (and (natp pc) (< pc (nfix count))
                (s03-check-all-pre-head-scalar-retirement-masks count))
    (s03-check-scalar-retirement-masks-at *s14-scalar-bank-list* pc))
  :hints (("Goal" :induct (s03-check-all-pre-head-scalar-retirement-masks count)
           :in-theory (enable s03-check-all-pre-head-scalar-retirement-masks)))))

(local (defthmd s03-checking-a-retirement-mask-row-includes-every-listed-scalar-bank
  (implies (and (assoc-equal bank banks)
                (s03-check-scalar-retirement-masks-at banks pc))
    (equal (s260-scalar-write-gate bank pc 1)
           (if (eq bank (caadr (nth pc *s14-pc-insns*))) 1 0)))
  :hints (("Goal" :induct (assoc-equal bank banks)
           :in-theory (e/d (s03-check-scalar-retirement-masks-at assoc-equal)
                           (s260-scalar-write-gate nth))))))

(local (defthmd s03-a-zero-store-disables-the-scalar-write-observer
  (equal (s260-scalar-write-gate bank pc 0) 0)
  :hints (("Goal" :in-theory (enable s260-scalar-write-gate)))))

(defthmd s03-the-scalar-write-observer-enables-only-the-decoded-retirement-bank
  (implies (and (natp pc) (< pc 98) (s03-scalar-bank-row bank) (bitp store))
    (equal (s260-scalar-write-gate bank pc store)
           (if (eq bank (caadr (nth pc *s14-pc-insns*))) store 0)))
  :hints (("Goal" :cases ((equal store 1))
           :use ((:instance s03-checking-the-retirement-masks-includes-every-smaller-instruction
                            (count 98))
                 (:instance s03-checking-a-retirement-mask-row-includes-every-listed-scalar-bank
                            (banks *s14-scalar-bank-list*)))
           :in-theory (union-theories '(s03-scalar-bank-row bitp s03-a-zero-store-disables-the-scalar-write-observer
                                        (:e s03-check-all-pre-head-scalar-retirement-masks) (:e equal) (:e nfix))
                                      (theory 'minimal-theory))
           :do-not-induct t)))
