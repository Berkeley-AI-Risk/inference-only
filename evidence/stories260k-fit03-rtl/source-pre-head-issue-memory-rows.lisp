(in-package "SV")
(include-book "source-pre-head-wait-memory-rows"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-hold-work-gates"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "std/lists/sets" :dir :system))
(local (include-book "centaur/sv/svex/env-ops" :dir :system))
(local (include-book "centaur/sv/svex/alist-thms" :dir :system))

;; Memory rows are independent of the arithmetic issue contact. Set it
;; aside to reuse the quiet-memory proof on an actual issue clock.
(local (defun s03-close-observed-issue-gate (pre)
  (svex-env-acons (make-svar :name '("core" . "issue")) 0 pre)))

(local (defthmd s03-a-source-probe-key-is-the-issue-key-exactly-for-the-issue-path
  (iff (svar-equiv (make-svar :name path) (make-svar :name '("core" . "issue")))
       (equal path '("core" . "issue")))
  :hints (("Goal"
           :use ((:instance svar->name$inline-of-svar-fix-x (x (make-svar :name path)))
                 (:instance svar->name$inline-of-svar-fix-x (x (make-svar :name '("core" . "issue")))))
           :in-theory (union-theories '(svar-equiv svar->name-of-svar (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-only-the-issue-pin-changes-when-its-observed-gate-is-closed
  (equal (s260-pin path (s03-close-observed-issue-gate pre))
         (if (equal path '("core" . "issue")) 0 (s260-pin path pre)))
  :hints (("Goal"
           :in-theory (union-theories '(s260-pin s03-close-observed-issue-gate svex-env-lookup-in-svex-env-acons
                                        s03-a-source-probe-key-is-the-issue-key-exactly-for-the-issue-path (:e 4vec-fix))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-closing-the-issue-gate-frames-unrelated-port-lists
  (implies (not (member-equal '("core" . "issue") paths))
    (equal (s260-port-values paths (s03-close-observed-issue-gate pre))
           (s260-port-values paths pre)))
  :hints (("Goal" :induct (len paths)
           :in-theory (union-theories '(s260-port-values s03-close-observed-issue-gate
                                        svex-env-lookup-in-svex-env-acons len member-equal endp
                                        s03-a-source-probe-key-is-the-issue-key-exactly-for-the-issue-path
                                        (:e 4vec-fix) car-cons cdr-cons cons-equal)
                                      (theory 'minimal-theory)))
          ("Subgoal *1/1"
           :use ((:instance s03-a-source-probe-key-is-the-issue-key-exactly-for-the-issue-path
                            (path (car paths))))))))

(local (defthm s03-the-issue-contact-is-not-in-any-scalar-fetch-group
  (not (member-equal '("core" . "issue") (s260-scalar-fetch-ports count bank)))
  :hints (("Goal" :induct (s260-scalar-fetch-ports count bank)
           :in-theory (enable s260-scalar-fetch-ports member-equal)))))

(local (defun s03-local-memory-does-not-read-the-issue-contact-p (banks)
  (if (endp banks)
      t
    (b* (((list bank read write stored &) (car banks))
         (address-ports (assoc-eq bank *s14-bank-address-ports*)))
      (and (or (member-eq bank '(:kc :vc)) stored
               (and (not (equal read "issue")) (not (equal write "issue"))
                    (not (equal (cadr address-ports) "issue"))
                    (not (equal (caddr address-ports) "issue"))))
           (s03-local-memory-does-not-read-the-issue-contact-p (cdr banks)))))))

(local (defthmd s03-all-fitted-local-bank-data-and-address-ports-are-distinct-from-the-issue-contact
  (s03-local-memory-does-not-read-the-issue-contact-p *s14-model-banks*)
  :hints (("Goal"
           :in-theory (union-theories '((:e s03-local-memory-does-not-read-the-issue-contact-p))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-closing-the-issue-gate-does-not-change-local-memory-rows
  (implies (s03-local-memory-does-not-read-the-issue-contact-p banks)
    (equal (s260-local-bank-rows banks writep (s03-close-observed-issue-gate pre) post)
           (s260-local-bank-rows banks writep pre post)))
  :hints (("Goal" :induct (s260-local-bank-rows banks writep pre post)
           :in-theory (union-theories '(s260-local-bank-rows s03-local-memory-does-not-read-the-issue-contact-p
                                        s260-core-pin s03-only-the-issue-pin-changes-when-its-observed-gate-is-closed
                                        s03-closing-the-issue-gate-frames-unrelated-port-lists
                                        s03-the-issue-contact-is-not-in-any-scalar-fetch-group
                                        member-equal endp atom car-cons cdr-cons cons-equal
                                        (:e equal) (:e cons) (:e consp))
                                      (theory 'minimal-theory))
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/2" :do-not-induct t))))

(local (defthmd s03-the-issue-contact-is-outside-the-kv-port-lists
  (implies (and (member-equal unit '("kc_mem_bank" "vc_mem_bank"))
                (member-equal half '(0 1))
                (member-equal field '("CEA" "CEB" "ADA" "ADB" "DI" "DO")))
    (not (member-equal '("core" . "issue") (s260-bank-plane-ports 16 unit half (list field)))))
  :hints (("Goal" :cases ((equal unit "kc_mem_bank") (equal half 0)
                          (equal field "CEA") (equal field "CEB") (equal field "ADA")
                          (equal field "ADB") (equal field "DI"))
           :in-theory (union-theories '(member-equal (:e s260-bank-plane-ports) (:e cons) (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-closing-the-issue-gate-does-not-change-kv-rows
  (implies (and (member-equal unit '("kc_mem_bank" "vc_mem_bank")) (member-equal half '(0 1)))
    (equal (s260-kv-half-row bank unit half writep (s03-close-observed-issue-gate pre) post)
           (s260-kv-half-row bank unit half writep pre post)))
  :hints (("Goal" :cases (writep)
           :in-theory (union-theories '(s260-kv-half-row s03-closing-the-issue-gate-frames-unrelated-port-lists
                                        s03-the-issue-contact-is-outside-the-kv-port-lists
                                        (:e equal) (:e member-equal))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-closing-the-issue-gate-does-not-change-tape-or-rom-rows
  (and (equal (s260-rom-rows (s03-close-observed-issue-gate pre) post) (s260-rom-rows pre post))
       (equal (s260-tape-row writep (s03-close-observed-issue-gate pre) post)
              (s260-tape-row writep pre post)))
  :hints (("Goal" :cases (writep)
           :in-theory (union-theories '(s260-rom-rows s260-tape-row s260-core-pin
                                        s03-only-the-issue-pin-changes-when-its-observed-gate-is-closed
                                        (:e equal))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-closing-the-issue-gate-leaves-every-memory-row-intact
  (equal (s260-source-access-rows writep (s03-close-observed-issue-gate pre) post)
         (s260-source-access-rows writep pre post))
  :hints (("Goal"
           :use s03-all-fitted-local-bank-data-and-address-ports-are-distinct-from-the-issue-contact
           :in-theory (union-theories '(s260-source-access-rows s03-closing-the-issue-gate-does-not-change-local-memory-rows
                                        s03-closing-the-issue-gate-does-not-change-kv-rows
                                        s03-closing-the-issue-gate-does-not-change-tape-or-rom-rows
                                        (:e member-equal) (:e equal))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-setting-only-the-issue-gate-low-completes-the-quiet-wait-gates
  (implies (s03-all-observed-pins-zero-p (remove-equal '("core" . "issue") paths) pre)
    (s03-all-observed-pins-zero-p paths (s03-close-observed-issue-gate pre)))
  :hints (("Goal" :induct (len paths)
           :in-theory (e/d (s03-all-observed-pins-zero-p remove-equal
                            s03-only-the-issue-pin-changes-when-its-observed-gate-is-closed)
                           (s260-pin s03-close-observed-issue-gate))))))

(local (defthmd s03-the-wait-memory-enables-are-all-in-the-issue-memory-inventory
  (subsetp-equal (remove-equal '("core" . "issue") *s03-wait-ordinary-enable-paths*)
                 *s03-issue-memory-enable-paths*)
  :hints (("Goal"
           :in-theory (union-theories '((:e remove-equal) (:e subsetp-equal))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-zero-issue-memory-enables-silence-every-rom-read
  (implies (s03-all-observed-pins-zero-p *s03-issue-memory-enable-paths* pre)
    (equal (s260-rom-rows pre post) nil))
  :hints (("Goal"
           :use ((:instance s03-a-zero-observed-pin-is-zero-at-every-listed-path
                            (path '("core" . "weight_read")) (paths *s03-issue-memory-enable-paths*) (sample pre))
                 (:instance s03-a-zero-observed-pin-is-zero-at-every-listed-path
                            (path '("core" "rotary_rom" . "CE")) (paths *s03-issue-memory-enable-paths*) (sample pre))
                 (:instance s03-a-zero-observed-pin-is-zero-at-every-listed-path
                            (path '("core" "exponential" . "request_valid_i"))
                            (paths *s03-issue-memory-enable-paths*) (sample pre)))
           :in-theory (union-theories '(s260-rom-rows s260-core-pin s260-observed-lane
                                        (:e member-equal) (:e equal) (:e binary-append))
                                      (theory 'minimal-theory))))))

(defthmd s03-the-issue-memory-enables-leave-only-the-service-tape-write-row
  (implies (s03-all-observed-pins-zero-p *s03-issue-memory-enable-paths* pre)
    (and (equal (s260-source-access-rows nil pre post) nil)
         (equal (s260-source-access-rows t pre post) (s260-tape-row t pre post))))
  :hints (("Goal"
           :use (s03-the-wait-memory-enables-are-all-in-the-issue-memory-inventory
                 s03-zero-issue-memory-enables-silence-every-rom-read
                 (:instance s03-zero-observed-pins-hold-for-a-subset
                            (paths (remove-equal '("core" . "issue") *s03-wait-ordinary-enable-paths*))
                            (all *s03-issue-memory-enable-paths*) (sample pre))
                 (:instance s03-setting-only-the-issue-gate-low-completes-the-quiet-wait-gates
                            (paths *s03-wait-ordinary-enable-paths*))
                 (:instance s03-the-ordinary-wait-gates-leave-only-the-rom-read-and-service-tape-write-rows
                            (pre (s03-close-observed-issue-gate pre))))
           :in-theory (union-theories '(s03-closing-the-issue-gate-leaves-every-memory-row-intact
                                        s03-closing-the-issue-gate-does-not-change-tape-or-rom-rows)
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
