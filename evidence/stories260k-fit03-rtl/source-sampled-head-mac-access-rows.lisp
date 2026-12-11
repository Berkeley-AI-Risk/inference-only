(in-package "SV")
(include-book "source-sampled-quiet-core-effects"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-head-mac-access-gates"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "std/lists/append" :dir :system))
(local (include-book "std/lists/take" :dir :system))

(local (defthmd s03-the-quiet-mac-observer-port-inventory-sets-each-listed-port-to-zero
  (implies (and (member-equal path *s03-head-mac-unrelated-access-paths*)
                (s03-all-observed-pins-zero-p *s03-head-mac-unrelated-access-paths* pre))
    (equal (s260-pin path pre) 0))
  :hints (("Goal"
           :use ((:instance s03-a-zero-observed-pin-is-zero-at-every-listed-path
                            (paths *s03-head-mac-unrelated-access-paths*) (sample pre)))
           :in-theory (theory 'minimal-theory)))))

(local (defthmd s03-zero-enables-leave-no-nonzero-entry-in-an-observed-group
  (implies (s03-all-observed-pins-zero-p paths pre)
    (and (equal (remove-equal 0 (s260-port-values paths pre)) nil)
         (iff (consp (s260-port-values paths pre)) (consp paths))))
  :hints (("Goal" :induct (len paths)
           :in-theory (e/d (s03-all-observed-pins-zero-p s260-port-values s260-pin remove-equal)
                           (svex-env-lookup))))))

(local (defthmd s03-the-quiet-mac-observer-port-inventory-disables-each-listed-group
  (implies (and (consp paths) (subsetp-equal paths *s03-head-mac-unrelated-access-paths*)
                (s03-all-observed-pins-zero-p *s03-head-mac-unrelated-access-paths* pre))
    (equal (s260-common-enable (s260-port-values paths pre)) 0))
  :hints (("Goal"
           :use (s03-zero-enables-leave-no-nonzero-entry-in-an-observed-group
                 (:instance s03-zero-observed-pins-hold-for-a-subset
                            (all *s03-head-mac-unrelated-access-paths*) (sample pre)))
           :in-theory (union-theories '(s260-common-enable (:e equal) (:e consp)) (theory 'minimal-theory))))))

(local (defthmd s03-the-quiet-mac-observer-emits-no-packed-cache-rows
  (implies (and (s03-all-observed-pins-zero-p *s03-head-mac-unrelated-access-paths* pre)
                (member-equal unit '("kc_mem_bank" "vc_mem_bank")) (member-equal half '(0 1)))
    (equal (s260-kv-half-row bank unit half writep pre post) nil))
  :hints (("Goal" :cases ((equal unit "kc_mem_bank") (equal half 0) writep)
           :in-theory (union-theories '(s260-kv-half-row s260-observed-lane member-equal
                                        s03-the-quiet-mac-observer-port-inventory-disables-each-listed-group
                                        (:e equal) (:e s260-bank-plane-ports) (:e subsetp-equal))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-quiet-mac-observer-emits-only-its-enabled-weight-row-and-no-tape
  (let ((gate (s260-core-pin "weight_read" pre)) (address (s260-core-pin "weight_addr" pre)))
    (implies (and (s03-all-observed-pins-zero-p *s03-head-mac-unrelated-access-paths* pre)
                  (equal (s260-pin '("tape_ram" . "CEA") pre) 0) (bitp gate))
      (and (equal (s260-rom-rows pre post)
                  (if (equal gate 1) (list (list :weights (s260-address-from-pins :weights address)
                                                (s260-pin-word (s260-core-pin "weight_q" post) 10 t))) nil))
           (equal (s260-tape-row nil pre post) nil) (equal (s260-tape-row t pre post) nil))))
  :hints (("Goal"
           :in-theory (union-theories '(s260-rom-rows s260-tape-row s260-core-pin s260-observed-lane
                                        s03-the-quiet-mac-observer-port-inventory-sets-each-listed-port-to-zero
                                        binary-append car-cons cdr-cons endp bitp (:e member-equal) (:e equal) (:e consp))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-at-pc-99-the-scalar-retirement-mask-disables-every-observed-scalar
  (implies (member-eq bank '(:token :ss :den :a :b :c :e :best :winner))
    (equal (s260-scalar-write-gate bank 99 store) 0))
  :hints (("Goal" :in-theory (union-theories '(s260-scalar-write-gate member-equal assoc-equal
                                              (:e nth) (:e natp) (:e equal)) (theory 'minimal-theory))))))

(local (defthmd s03-the-mac-local-bank-rows-are-normalization-logit-or-the-logit-retirement
  (let* ((read (s260-core-pin "n_re" pre)) (write (s260-core-pin "logit_we" pre))
         (row (s260-core-pin "logit_ra" pre)) (column (s260-core-pin "n_ra" pre))
         (dest (s260-core-pin "logit_wa" pre)))
    (implies (and (s03-all-observed-pins-zero-p *s03-head-mac-unrelated-access-paths* pre)
                  (equal (s260-core-pin "pc" pre) 99) (equal (s260-core-pin "logit_re" pre) read)
                  (bitp read) (bitp write) (natp row) (natp column) (natp dest))
      (equal (s260-local-bank-rows *s14-model-banks* writep pre post)
             (if writep
                 (if (equal write 1) (list (list :logit (list :logit dest)
                                                 (s260-pin-word (s260-core-pin "result" pre) 40 t))) nil)
               (if (equal read 1) (list (list :n (list :n column) (s260-pin-word (s260-core-pin "n_q" post) 16 t))
                                       (list :logit (list :logit row)
                                             (s260-pin-word (s260-core-pin "logit_q" post) 40 t))) nil)))))
  :hints (("Goal" :cases (writep)
           :in-theory (union-theories '(s260-local-bank-rows s260-observed-lane s260-core-pin
                                        s260-address-from-pins binary-append bitp car-cons cdr-cons
                                        s03-at-pc-99-the-scalar-retirement-mask-disables-every-observed-scalar
                                        s03-the-quiet-mac-observer-port-inventory-disables-each-listed-group
                                        s03-the-quiet-mac-observer-port-inventory-sets-each-listed-port-to-zero
                                        (:e string-append) (:e assoc-equal) (:e s260-scalar-fetch-ports)
                                        (:e subsetp-equal) (:e member-equal) (:e equal) (:e consp) (:e endp))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defthmd s03-the-tied-mac-observer-accesses-exactly-the-three-selected-fetch-rows-and-the-retiring-logit-row
  (let* ((read (s260-core-pin "n_re" pre)) (write (s260-core-pin "logit_we" pre))
         (row (s260-core-pin "logit_ra" pre)) (column (s260-core-pin "n_ra" pre))
         (dest (s260-core-pin "logit_wa" pre)) (address (s260-core-pin "weight_addr" pre)))
    (implies (and (s03-all-observed-pins-zero-p *s03-head-mac-unrelated-access-paths* pre)
                  (equal (s260-pin '("tape_ram" . "CEA") pre) 0)
                  (equal (s260-core-pin "pc" pre) 99) (equal (s260-core-pin "logit_re" pre) read)
                  (equal (s260-core-pin "weight_read" pre) read)
                  (bitp read) (bitp write) (natp row) (natp column) (natp dest))
      (and (equal (s260-source-access-rows nil pre post)
                  (if (equal read 1)
                      (list (list :n (list :n column) (s260-pin-word (s260-core-pin "n_q" post) 16 t))
                            (list :logit (list :logit row) (s260-pin-word (s260-core-pin "logit_q" post) 40 t))
                            (list :weights (s260-address-from-pins :weights address)
                                  (s260-pin-word (s260-core-pin "weight_q" post) 10 t))) nil))
           (equal (s260-source-access-rows t pre post)
                  (if (equal write 1)
                      (list (list :logit (list :logit dest) (s260-pin-word (s260-core-pin "result" pre) 40 t))) nil))
           (equal (s260-tape-row t pre post) nil))))
  :hints (("Goal"
           :in-theory (union-theories '(s260-source-access-rows binary-append car-cons cdr-cons endp
                                        s03-the-quiet-mac-observer-emits-no-packed-cache-rows
                                        s03-the-quiet-mac-observer-emits-only-its-enabled-weight-row-and-no-tape
                                        s03-the-mac-local-bank-rows-are-normalization-logit-or-the-logit-retirement
                                        (:e member-equal) (:e equal) (:e consp))
                                      (theory 'minimal-theory))
           :do-not-induct t)))
