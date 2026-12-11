(in-package "SV")
(include-book "source-sampled-quiet-core-effects"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-head-clear-access-gates"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "std/lists/append" :dir :system))
(local (include-book "std/lists/take" :dir :system))

(local (defthmd s03-the-quiet-clear-observer-port-inventory-sets-each-listed-port-to-zero
  (implies (and (member-equal path *s03-head-clear-unrelated-access-paths*)
                (s03-all-observed-pins-zero-p *s03-head-clear-unrelated-access-paths* pre))
    (equal (s260-pin path pre) 0))
  :hints (("Goal"
           :use ((:instance s03-a-zero-observed-pin-is-zero-at-every-listed-path
                            (paths *s03-head-clear-unrelated-access-paths*) (sample pre)))
           :in-theory (theory 'minimal-theory)))))

(local (defthmd s03-zero-enables-leave-no-nonzero-entry-in-an-observed-group
  (implies (s03-all-observed-pins-zero-p paths pre)
    (and (equal (remove-equal 0 (s260-port-values paths pre)) nil)
         (iff (consp (s260-port-values paths pre)) (consp paths))))
  :hints (("Goal" :induct (len paths)
           :in-theory (e/d (s03-all-observed-pins-zero-p s260-port-values s260-pin remove-equal)
                           (svex-env-lookup))))))

(local (defthmd s03-the-quiet-clear-observer-port-inventory-disables-each-listed-group
  (implies (and (consp paths) (subsetp-equal paths *s03-head-clear-unrelated-access-paths*)
                (s03-all-observed-pins-zero-p *s03-head-clear-unrelated-access-paths* pre))
    (equal (s260-common-enable (s260-port-values paths pre)) 0))
  :hints (("Goal"
           :use (s03-zero-enables-leave-no-nonzero-entry-in-an-observed-group
                 (:instance s03-zero-observed-pins-hold-for-a-subset
                            (all *s03-head-clear-unrelated-access-paths*) (sample pre)))
           :in-theory (union-theories '(s260-common-enable (:e equal) (:e consp)) (theory 'minimal-theory))))))

(local (defthmd s03-the-quiet-clear-observer-emits-no-packed-cache-rows
  (implies (and (s03-all-observed-pins-zero-p *s03-head-clear-unrelated-access-paths* pre)
                (member-equal unit '("kc_mem_bank" "vc_mem_bank")) (member-equal half '(0 1)))
    (equal (s260-kv-half-row bank unit half writep pre post) nil))
  :hints (("Goal" :cases ((equal unit "kc_mem_bank") (equal half 0) writep)
           :in-theory (union-theories '(s260-kv-half-row s260-observed-lane member-equal
                                        s03-the-quiet-clear-observer-port-inventory-disables-each-listed-group
                                        (:e equal) (:e s260-bank-plane-ports) (:e subsetp-equal))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-quiet-clear-observer-emits-no-rom-or-tape-rows
  (implies (and (s03-all-observed-pins-zero-p *s03-head-clear-unrelated-access-paths* pre)
                (equal (s260-pin '("tape_ram" . "CEA") pre) 0))
    (and (equal (s260-rom-rows pre post) nil)
         (equal (s260-tape-row nil pre post) nil) (equal (s260-tape-row t pre post) nil)))
  :hints (("Goal"
           :in-theory (union-theories '(s260-rom-rows s260-tape-row s260-core-pin s260-observed-lane
                                        s03-the-quiet-clear-observer-port-inventory-sets-each-listed-port-to-zero
                                        binary-append (:e member-equal) (:e equal) (:e consp))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-at-pc-98-the-scalar-retirement-mask-disables-every-observed-scalar
  (implies (member-eq bank '(:token :ss :den :a :b :c :e :best :winner))
    (equal (s260-scalar-write-gate bank 98 store) 0))
  :hints (("Goal" :in-theory (union-theories '(s260-scalar-write-gate member-equal assoc-equal
                                              (:e nth) (:e natp) (:e equal)) (theory 'minimal-theory))))))

(local (defthmd s03-the-only-local-bank-row-at-the-clear-pc-is-the-selected-logit-write
  (implies (and (s03-all-observed-pins-zero-p *s03-head-clear-unrelated-access-paths* pre)
                (equal (s260-core-pin "pc" pre) 98)
                (bitp (s260-core-pin "logit_we" pre)) (natp (s260-core-pin "logit_wa" pre)))
    (equal (s260-local-bank-rows *s14-model-banks* writep pre post)
           (if (and writep (equal (s260-core-pin "logit_we" pre) 1))
               (list (list :logit (list :logit (s260-core-pin "logit_wa" pre))
                          (s260-pin-word (s260-core-pin "result" pre) 40 t)))
             nil)))
  :hints (("Goal" :cases (writep)
           :in-theory (union-theories '(s260-local-bank-rows s260-observed-lane s260-core-pin
                                        s260-address-from-pins binary-append bitp car-cons cdr-cons
                                        s03-at-pc-98-the-scalar-retirement-mask-disables-every-observed-scalar
                                        s03-the-quiet-clear-observer-port-inventory-disables-each-listed-group
                                        s03-the-quiet-clear-observer-port-inventory-sets-each-listed-port-to-zero
                                        (:e string-append) (:e assoc-equal) (:e s260-scalar-fetch-ports)
                                        (:e subsetp-equal) (:e member-equal) (:e equal) (:e consp) (:e endp))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defthmd s03-the-logit-clear-observer-reads-no-bank-and-writes-only-the-selected-logit-row
  (let ((write (s260-core-pin "logit_we" pre))
        (row (s260-core-pin "logit_wa" pre))
        (word (s260-pin-word (s260-core-pin "result" pre) 40 t)))
    (implies (and (s03-all-observed-pins-zero-p *s03-head-clear-unrelated-access-paths* pre)
                  (equal (s260-core-pin "pc" pre) 98)
                  (equal (s260-pin '("tape_ram" . "CEA") pre) 0)
                  (bitp write) (natp row))
      (and (equal (s260-source-access-rows nil pre post) nil)
           (equal (s260-source-access-rows t pre post)
                  (if (equal write 1) (list (list :logit (list :logit row) word)) nil)))))
  :hints (("Goal"
           :in-theory (union-theories '(s260-source-access-rows binary-append car-cons cdr-cons endp
                                        s03-the-quiet-clear-observer-emits-no-packed-cache-rows
                                        s03-the-quiet-clear-observer-emits-no-rom-or-tape-rows
                                        s03-the-only-local-bank-row-at-the-clear-pc-is-the-selected-logit-write
                                        (:e member-equal) (:e equal) (:e consp))
                                      (theory 'minimal-theory))
           :do-not-induct t)))

(local (defthmd s03-the-observer-at-pc-98-has-one-immediate-copy-operand-and-one-logit-write-destination
  (implies (and (natp row) (equal (s260-core-pin "logit_wa" pre) row))
    (and (equal (nth 98 *s260-mux-roles*) '(:copy (:immediate)))
         (equal (s260-source-issue-target 98 pre) (list :logit row))))
  :hints (("Goal"
           :in-theory (e/d (s260-source-issue-target s260-observed-destinations s260-address-from-pins natp)
                           (s260-core-pin))
           :do-not-induct t))))

(local (defthmd s03-the-copy-observer-operand-word-is-the-measured-first-mux
  (equal (take 1 (s260-port-values (s260-operand-outputs) pre)) (list (s260-core-pin "arg0" pre)))
  :hints (("Goal"
           :in-theory (e/d (s260-port-values s260-core-pin s260-pin take (:e s260-operand-outputs))
                           (svex-env-lookup))))))

(defthmd s03-the-observer-of-the-clear-copy-exposes-the-ordered-immediate-issue-and-zero-logit-write
  (implies (and (s03-all-observed-pins-zero-p *s03-head-clear-unrelated-access-paths* pre)
                (equal (s260-core-pin "pc" pre) 98) (equal (s260-core-pin "op" pre) 0)
                (equal (s260-core-pin "multiply" pre) 0)
                (equal (s260-core-pin "issue" pre) (if (equal age 2) 1 0))
                (equal (s260-core-pin "logit_we" pre) (if (equal age 7) 1 0))
                (equal (s260-core-pin "arg0" pre) 0)
                (implies (equal age 7) (equal (s260-core-pin "result" pre) 0))
                (equal (s260-core-pin "logit_wa" pre) row) (natp row)
                (equal (s260-pin '("tape_ram" . "CEA") pre) 0)
                (equal (s260-pin '("core" "divider" . "busy_q") post) 0)
                (equal (s260-pin '("core" "root" . "busy_q") post) 0))
    (equal (s03-core-effect-observation pre post owner earlier-reads)
           (mv (cond ((equal age 2) (list (list :issue owner :copy '((:immediate 0)) (list :logit row))))
                     ((equal age 7) (list (list :write owner (list :logit row) 0)))
                     (t nil))
               nil nil)))
  :hints (("Goal"
           :use (s03-the-logit-clear-observer-reads-no-bank-and-writes-only-the-selected-logit-row
                 s03-the-observer-at-pc-98-has-one-immediate-copy-operand-and-one-logit-write-destination
                 s03-the-copy-observer-operand-word-is-the-measured-first-mux)
           :in-theory (union-theories '(s03-core-effect-observation s260-issued-computation s260-engine-launch
                                        s260-issue-events s260-observed-args s260-reorder-source-reads s260-effect-rows
                                        s260-tape-row s260-observed-lane s260-core-pin
                                        len take binary-append car-cons cdr-cons
                                        (:e natp) (:e s260-operation-arity) (:e s260-pin-word)
                                        (:e nth) (:e bitp) (:e len) (:e endp) (:e zp) (:e binary-+) (:e unary--)
                                        (:e member-equal) (:e equal) (:e assoc-eq))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
