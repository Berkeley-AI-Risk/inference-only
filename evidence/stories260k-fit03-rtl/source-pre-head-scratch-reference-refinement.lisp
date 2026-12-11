(in-package "SV")
(include-book "source-pre-head-scratch-cursor"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-scratch-reference-addresses"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "attention-transactions/attention-transactions" :dir :fit14-source-library
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(local (defthmd s03-an-ordinary-reference-bank-uses-a-word-of-at-most-64-bits
  (implies (s03-ordinary-reference-bank-row bank)
    (and (natp (cadr (s03-ordinary-reference-bank-row bank)))
         (<= (cadr (s03-ordinary-reference-bank-row bank)) 64)
         (not (member-equal bank '(:rom :tape :kc :vc)))
         (member-equal (s03-ordinary-reference-bank-row bank) *s260-local-arrays*)))
  :hints (("Goal" :in-theory (enable s03-ordinary-reference-bank-row assoc-equal member-equal)))))

(defthmd s03-a-proper-reference-address-is-its-bank-prefix-followed-by-its-final-index
  (implies (and (consp key) (true-listp key))
    (equal (append (butlast key 1) (list (car (last key)))) key))
  :hints (("Goal" :induct (len key) :in-theory (enable butlast take last))))

(local (defthmd s03-the-logical-write-only-changes-the-equal-ordinary-reference-address
  (implies (and (consp probe-key) (true-listp probe-key) (consp dest) (true-listp dest)
                (not (member-equal (car probe-key) '(:rom :tape))))
    (equal (acl2::tp-read probe-key (acl2::tp-write dest value ram) nil nil)
           (if (equal probe-key dest) (ifix value) (acl2::tp-read probe-key ram nil nil))))
  :hints (("Goal"
           :use ((:instance acl2::s14-scratch-read-after-real-m1-write (acl2::addr probe-key) (acl2::dst dest)
                            (acl2::value value) (acl2::ram ram) (acl2::rom nil) (acl2::tape nil))
                 (:instance s03-a-proper-reference-address-is-its-bank-prefix-followed-by-its-final-index (key probe-key))
                 (:instance s03-a-proper-reference-address-is-its-bank-prefix-followed-by-its-final-index (key dest)))
           :in-theory (e/d (member-equal) (acl2::tp-read acl2::tp-write butlast last))
           :do-not-induct t))))

(local (defthmd s03-splitting-an-ordinary-score-or-probability-address-retains-its-flat-index
  (implies (natp index) (equal (+ (* 128 (logtail 7 index)) (loghead 7 index)) index))
  :hints (("Goal" :use ((:instance bitops::logapp-of-logtail (bitops::n 7) (bitops::x index)))
           :in-theory (e/d (logapp ash) (bitops::logapp-of-logtail))))))

(local (defthmd s03-each-ordinary-flat-index-identifies-a-distinct-reference-word
  (implies (and (s03-ordinary-reference-bank-row bank) (natp index))
    (equal (s14-flat-address (s03-ordinary-reference-address-from-flat bank index)) index))
  :hints (("Goal"
           :use (s03-an-ordinary-reference-bank-uses-a-word-of-at-most-64-bits)
           :in-theory (e/d (s14-flat-address s03-ordinary-reference-address-from-flat
                            s03-splitting-an-ordinary-score-or-probability-address-retains-its-flat-index member-equal nth)
                           (loghead logtail s14-rom-offset acl2::tp-product s03-ordinary-reference-bank-row))
           :do-not-induct t))))

(local (defthmd s03-the-memory-write-data-contact-is-the-core-result
  (equal (cadr (cddddr (s260-port-values (s260-array-port-paths name) pre)))
         (s03-head-contact "result" pre))
  :hints (("Goal"
           :in-theory (e/d (s260-port-values s260-array-port-paths s260-array-fields s260-child-paths
                            s03-head-contact nth) (svex-env-lookup))
           :do-not-induct t))))

(local (defthmd s03-storing-the-encoded-result-uses-exactly-the-physical-bank-word-width
  (implies (and (natp width) (<= width 64))
    (equal (4vec-zero-ext width (loghead 64 result)) (loghead width result)))
  :hints (("Goal"
           :in-theory (enable 4vec-zero-ext 4vec->upper 4vec->lower 4vec 2vec-p 2vec->val
                              bitops::loghead-of-loghead-1)))))

(local (defthmd s03-the-physical-ordinary-scratch-select-and-logical-destination-agree
  (b* ((key (s03-ordinary-reference-address-from-flat bank probe))
       (dest (acl2::tp-address (cadr instruction) indexes)))
    (implies (and (s03-ordinary-reference-bank-row bank) (natp probe)
                  (implies (equal (caddr controls) 1) (natp (cadddr controls)))
                  (s03-ordinary-scratch-controls-match-transaction-keys-p bank controls age live store instruction indexes))
      (iff (and (equal (caddr controls) 1) (equal probe (cadddr controls)))
           (and (equal store 1) (equal key dest)))))
  :hints (("Goal"
           :use ((:instance s03-each-ordinary-flat-index-identifies-a-distinct-reference-word (index probe))
                 (:instance s03-each-ordinary-flat-index-identifies-a-distinct-reference-word (index (cadddr controls))))
           :in-theory (e/d (s03-ordinary-scratch-controls-match-transaction-keys-p s03-ordinary-reference-address-from-flat)
                           (s14-flat-address acl2::tp-address))
           :do-not-induct t))))

(defthm stories260k-fit03-a-matching-ordinary-scratch-word-stays-matched-after-a-checked-reference-store
  (b* ((row (s03-ordinary-reference-bank-row bank))
       (width (cadr row))
       (key (s03-ordinary-reference-address-from-flat bank probe))
       (dest (acl2::tp-address (cadr instruction) indexes))
       (reference (if (equal store 1) (acl2::tp-write dest value ram) ram))
       (before (s03-saved-ordinary-scratch-word row probe prior))
       (after (s03-saved-ordinary-scratch-word row probe next))
       (physical-write (and (equal (caddr controls) 1) (equal (cadddr controls) probe))))
    (implies (and row (natp probe) (consp dest) (true-listp dest)
                  (implies (equal (caddr controls) 1) (natp (cadddr controls)))
                  (s03-ordinary-scratch-controls-match-transaction-keys-p bank controls age live store instruction indexes)
                  (equal after (if physical-write (4vec-zero-ext width (loghead 64 value)) before))
                  (or (and (equal store 1) (equal key dest))
                      (equal before (loghead width (acl2::tp-read key ram nil nil)))))
      (equal after (loghead width (acl2::tp-read key reference nil nil)))))
  :hints (("Goal"
           :use (s03-an-ordinary-reference-bank-uses-a-word-of-at-most-64-bits
                 s03-the-physical-ordinary-scratch-select-and-logical-destination-agree
                 (:instance s03-storing-the-encoded-result-uses-exactly-the-physical-bank-word-width
                            (width (cadr (s03-ordinary-reference-bank-row bank))) (result value))
                 (:instance s03-the-logical-write-only-changes-the-equal-ordinary-reference-address
                            (probe-key (s03-ordinary-reference-address-from-flat bank probe))
                            (dest (acl2::tp-address (cadr instruction) indexes))))
           :in-theory (e/d (s03-ordinary-reference-address-from-flat member-equal)
                           (acl2::tp-read acl2::tp-write acl2::tp-address loghead logtail 4vec-zero-ext
                            s03-saved-ordinary-scratch-word s03-ordinary-scratch-controls-match-transaction-keys-p))
           :do-not-induct t))
  :rule-classes nil)

(local (defthmd s03-the-live-scratch-address-bindings-use-the-measured-canonical-coordinate
  (b* ((pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pin common)))))
    (implies (equal (s03-pre-head-saved-cursor prior) (list 1 0 pc age i j k ell pos limit))
      (equal (s03-pre-head-address-bindings pre)
             (s03-reference-scratch-address-environment pc i j k ell pos
               (s03-head-contact "token_operand" pre) (s03-head-contact "arg0" pre)))))
  :hints (("Goal"
           :use ((:instance s03-the-full-core-cursor-ports-read-the-saved-state-before-and-after-the-edge (pins pin)))
           :in-theory (e/d (s03-pre-head-address-bindings s03-reference-scratch-address-environment
                            s03-measured-paths s03-head-contact (:e s260-address-input-paths))
                           (svex-env-lookup s03-work-edge s03-source-edge-environment mv-nth))
           :do-not-induct t))))

(local (defthmd s03-a-resolved-reference-destination-is-a-nonempty-proper-list
  (and (consp (acl2::tp-address template indexes))
       (true-listp (acl2::tp-address template indexes)))
  :hints (("Goal" :in-theory (enable acl2::tp-address acl2::tp-indices)))))

(local (defthmd s03-an-ordinary-scratch-bank-cannot-write-without-a-retirement
  (implies (and (not (equal store 1))
                (s03-ordinary-scratch-controls-match-transaction-keys-p bank controls age live store instruction indexes))
    (not (equal (caddr controls) 1)))
  :hints (("Goal" :in-theory (enable s03-ordinary-scratch-controls-match-transaction-keys-p)))))

(defthm stories260k-fit03-a-released-physical-pre-head-clock-refines-the-reference-write-on-each-matching-ordinary-scratch-word
  (b* (((mv next pre &) (s03-work-edge (s03-source-edge-environment prior pin common)))
       (row (s03-ordinary-reference-bank-row bank))
       (cursor (list 1 0 pc age i j k ell pos limit))
       (instruction (nth pc *s14-pc-insns*))
       (indexes (pairlis$ '(acl2::i acl2::j acl2::k acl2::ell acl2::pos) (list i j k ell pos)))
       (dest (acl2::tp-address (cadr instruction) indexes))
       (key (s03-ordinary-reference-address-from-flat bank probe))
       (store (if (equal age (if (member-equal (car (s14-progress-decode pc pos)) '(9 11)) 127 7)) 1 0))
       (width (cadr row))
       (reference (if (equal store 1) (acl2::tp-write dest value ram) ram)))
    (implies (and row (s14-progress-domain cursor) (equal (s03-pre-head-saved-cursor prior) cursor)
                  (natp pc) (< pc 98) (equal (car pin) 1) (equal (s03-head-contact "cancel" pre) 0)
                  (natp probe) (< probe (caddr row))
                  (implies (equal store 1) (equal (s03-head-contact "result" pre) (loghead 64 value)))
                  (or (and (equal store 1) (equal key dest))
                      (equal (s03-saved-ordinary-scratch-word row probe prior)
                             (loghead width (acl2::tp-read key ram nil nil)))))
      (equal (s03-saved-ordinary-scratch-word row probe next)
             (loghead width (acl2::tp-read key reference nil nil)))))
  :hints (("Goal"
           :use (s03-the-live-scratch-address-bindings-use-the-measured-canonical-coordinate
                 s03-an-ordinary-reference-bank-uses-a-word-of-at-most-64-bits
                 (:instance s03-the-memory-write-data-contact-is-the-core-result
                            (name (car (s03-ordinary-reference-bank-row bank)))
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pin common)))))
                 (:instance stories260k-fit03-every-live-ordinary-scratch-port-addresses-its-reference-transaction-keys
                            (live 1)
                            (store (if (equal age (if (member-equal (car (s14-progress-decode pc pos)) '(9 11)) 127 7)) 1 0))
                            (token (s03-head-contact "token_operand" (mv-nth 1 (s03-work-edge
                                                       (s03-source-edge-environment prior pin common)))))
                            (arg0 (s03-head-contact "arg0" (mv-nth 1 (s03-work-edge
                                              (s03-source-edge-environment prior pin common))))))
                 (:instance s03-the-measured-ordinary-scratch-row-is-typed-on-every-released-live-pre-head-clock
                            (row (s03-ordinary-reference-bank-row bank)))
                 (:instance stories260k-fit03-the-canonical-live-pre-head-clock-determines-each-physical-scratch-read-and-write
                            (row (s03-ordinary-reference-bank-row bank)))
                 (:instance s03-an-ordinary-scratch-bank-cannot-write-without-a-retirement
                            (instruction (nth pc *s14-pc-insns*)) (live 1)
                            (store (if (equal age (if (member-equal (car (s14-progress-decode pc pos)) '(9 11)) 127 7)) 1 0))
                            (indexes (pairlis$ '(acl2::i acl2::j acl2::k acl2::ell acl2::pos) (list i j k ell pos)))
                            (controls (s03-pre-head-ordinary-scratch-controls (s03-ordinary-reference-bank-row bank)
                                        pc age 1 (if (equal age (if (member-equal (car (s14-progress-decode pc pos)) '(9 11)) 127 7)) 1 0)
                                        (s03-pre-head-address-bindings
                                          (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pin common)))))))
                 (:instance s03-a-resolved-reference-destination-is-a-nonempty-proper-list
                            (template (cadr (nth pc *s14-pc-insns*)))
                            (indexes (pairlis$ '(acl2::i acl2::j acl2::k acl2::ell acl2::pos) (list i j k ell pos))))
                 (:instance stories260k-fit03-a-matching-ordinary-scratch-word-stays-matched-after-a-checked-reference-store
                            (next (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior pin common))))
                            (instruction (nth pc *s14-pc-insns*)) (live 1)
                            (store (if (equal age (if (member-equal (car (s14-progress-decode pc pos)) '(9 11)) 127 7)) 1 0))
                            (indexes (pairlis$ '(acl2::i acl2::j acl2::k acl2::ell acl2::pos) (list i j k ell pos)))
                            (controls (s03-pre-head-ordinary-scratch-controls (s03-ordinary-reference-bank-row bank)
                                        pc age 1 (if (equal age (if (member-equal (car (s14-progress-decode pc pos)) '(9 11)) 127 7)) 1 0)
                                        (s03-pre-head-address-bindings
                                          (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pin common))))))))
           :in-theory (set-difference-theories
                        (union-theories '(s03-ordinary-scratch-controls-fit-p
                                          (:type-prescription s03-ordinary-reference-address-from-flat)
                                          unsigned-byte-p integer-range-p natp car-cons cdr-cons (:e bitp) (:e equal))
                                        (theory 'minimal-theory)) '(mv-nth))
           :do-not-induct t))
  :rule-classes nil)
