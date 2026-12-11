(in-package "SV")
(include-book "source-pre-head-scalar-reference-keys"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-scratch-reference-refinement"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(defund s03-marked-scalar-agrees-p (bank saved ram marks)
  (b* ((row (s03-scalar-bank-row bank))
       (key (list bank)))
    (implies (and row (acl2::s14-word-defined key marks))
      (equal (s03-selected-scalar-word bank (s03-saved-scalar-words t saved))
             (loghead (nth 4 row) (acl2::tp-read key ram nil nil))))))

(local (defthmd s03-a-source-scalar-is-a-named-internal-bank-of-width-at-most-sixty-four
  (b* ((row (s03-scalar-bank-row bank)))
    (implies row
      (and (not (acl2::s14-outside-scratch bank))
           (not (natp bank)) (integerp (nth 4 row)) (<= 0 (nth 4 row)) (<= (nth 4 row) 64))))
  :hints (("Goal" :in-theory (enable s03-scalar-bank-row acl2::s14-outside-scratch)))))

(local (defthmd s03-reference-writes-can-only-change-a-named-scalar-at-its-own-key
  (b* ((key (list bank)))
    (implies (and (s03-scalar-bank-row bank) (true-listp dest) (consp dest))
      (equal (acl2::tp-read key (acl2::tp-write dest value ram) nil nil)
             (if (equal key dest) (ifix value) (acl2::tp-read key ram nil nil)))))
  :hints (("Goal"
           :use (s03-a-source-scalar-is-a-named-internal-bank-of-width-at-most-sixty-four
                 (:instance acl2::s14-scratch-read-after-real-m1-write
                            (acl2::addr (list bank)) (acl2::dst dest) (acl2::value value)
                            (acl2::ram ram) (acl2::rom nil) (acl2::tape nil))
                 (:instance s03-a-proper-reference-address-is-its-bank-prefix-followed-by-its-final-index
                            (key dest))
                 (:instance s03-a-proper-reference-address-is-its-bank-prefix-followed-by-its-final-index
                            (key (list bank))))
           :in-theory (union-theories '(acl2::s14-outside-scratch member-equal car-cons cdr-cons
                                        (:e butlast) (:e last) (:e binary-append))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-the-last-field-of-a-named-scalar-key-is-its-bank
  (equal (car (last (list bank))) bank)
  :hints (("Goal" :in-theory (enable last)))))

(local (defthmd s03-a-marked-named-scalar-is-either-the-new-destination-or-was-previously-marked
  (b* ((key (list bank)))
    (implies (s03-scalar-bank-row bank)
      (iff (acl2::s14-word-defined key (acl2::s14-mark-word dest marks))
           (or (equal key dest) (acl2::s14-word-defined key marks)))))
  :hints (("Goal"
           :use (s03-a-source-scalar-is-a-named-internal-bank-of-width-at-most-sixty-four
                 s03-the-last-field-of-a-named-scalar-key-is-its-bank
                 (:instance acl2::s14-exact-definition-after-a-cold-shadow-store
                            (acl2::a (list bank)) (acl2::b dest) (acl2::marks marks)))
           :in-theory (union-theories '(acl2::s14-cold-group acl2::s14-cold-bit
                                        car-cons cdr-cons (:e nfix) (:e last) cons-equal)
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-a-defined-named-scalar-is-already-cropped-to-its-port-width
  (b* ((row (s03-scalar-bank-row bank))
       (width (nth 4 row)))
    (implies row
      (and (equal (4vec-concat width (loghead width word) 0) (loghead width word))
           (equal (4vec-concat width (loghead 64 word) 0) (loghead width word)))))
  :hints (("Goal"
           :use (s03-a-source-scalar-is-a-named-internal-bank-of-width-at-most-sixty-four)
           :in-theory (enable 4vec-concat 4vec->upper 4vec->lower 4vec 2vec-p 2vec->val
                              bitops::loghead-of-loghead-2)))))

(local (defthmd s03-a-resolved-reference-destination-is-a-proper-key-in-the-same-bank
  (b* ((key (acl2::tp-address template indexes)))
    (and (true-listp key) (consp key) (equal (car key) (car template))))
  :hints (("Goal" :in-theory (enable acl2::tp-address acl2::tp-indices)))))

(local (defthmd s03-loghead-of-an-integer-fixed-value
  (equal (loghead width (ifix word)) (loghead width word))
  :hints (("Goal" :in-theory (enable loghead)))))

(local (defthmd s03-clock-marks-use-the-same-decoded-instruction-as-the-reference-ram
  (equal (acl2::s03-reference-clock-scratch-marks rom sampled marks)
         (if (acl2::s03-reference-clock-retires-instruction-p rom sampled)
             (acl2::s14-marks-after-instruction (acl2::s03-sampled-decoded-instruction sampled) marks)
           marks))
  :hints (("Goal" :in-theory (enable acl2::s03-reference-clock-scratch-marks
                                    acl2::s03-sampled-decoded-instruction)))))

(defthm stories260k-fit03-a-released-matching-sampled-core-clock-preserves-each-marked-physical-scalar
  (b* ((common (s260-source-configuration))
       ((mv next pre &) (s03-work-edge (s03-source-edge-environment prior pin common)))
       ((mv sampled-next & &) (acl2::ts-core-clock rom sampled))
       (cursor (list 1 0 pc age i j k ell pos limit))
       (value (cadddr (acl2::s03-sampled-decoded-transaction rom sampled)))
       (retire (acl2::s03-reference-clock-retires-instruction-p rom sampled))
       (marks-next (acl2::s03-reference-clock-scratch-marks rom sampled marks)))
    (implies (and (s03-scalar-bank-row bank)
                  (s03-sampled-source-cursor-aligned-p prior rom sampled greedy tail shadow dirty)
                  (equal (s03-pre-head-saved-cursor prior) cursor)
                  (consp (acl2::tp-get :plan sampled)) (natp pc) (< pc 98)
                  (equal (car pin) 1) (equal (s03-head-contact "cancel" pre) 0)
                  (acl2::s03-sampled-latched-transaction-matches-p rom sampled)
                  (implies retire (equal (s03-head-contact "result" pre) (loghead 64 value)))
                  (s03-marked-scalar-agrees-p bank prior (acl2::tp-get :ram sampled) marks))
      (s03-marked-scalar-agrees-p bank next (acl2::tp-get :ram sampled-next) marks-next)))
  :hints (("Goal"
           :use (s03-the-selected-pre-head-template-has-the-numbered-site-arguments
                 s03-the-sampled-and-source-pre-head-retirement-clocks-agree
                 s03-a-sampled-pre-head-scalar-destination-has-no-array-index
                 (:instance stories260k-fit03-every-released-live-pre-head-clock-exposes-its-decoded-operation-and-actual-execution-contacts
                            (common (s260-source-configuration)))
                 (:instance stories260k-fit03-a-pre-head-clock-updates-only-the-selected-physical-scalar-destination
                            (common (s260-source-configuration)) (pins pin))
                 (:instance acl2::stories260k-fit03-the-sampled-reference-ram-changes-only-at-the-decoded-retirement-with-the-current-transaction
                            (acl2::rom rom) (acl2::engine sampled))
                 (:instance s03-a-resolved-reference-destination-is-a-proper-key-in-the-same-bank
                            (template (cadar (acl2::s03-sampled-decoded-instruction sampled)))
                            (indexes (cadr (acl2::s03-sampled-decoded-instruction sampled))))
                 (:instance s03-reference-writes-can-only-change-a-named-scalar-at-its-own-key
                            (dest (acl2::tp-address (cadar (acl2::s03-sampled-decoded-instruction sampled))
                                                   (cadr (acl2::s03-sampled-decoded-instruction sampled))))
                            (ram (acl2::tp-get :ram sampled))
                            (value (cadddr (acl2::s03-sampled-decoded-transaction rom sampled))))
                 (:instance s03-a-marked-named-scalar-is-either-the-new-destination-or-was-previously-marked
                            (dest (acl2::tp-address (cadar (acl2::s03-sampled-decoded-instruction sampled))
                                                   (cadr (acl2::s03-sampled-decoded-instruction sampled)))))
                 (:instance s03-a-defined-named-scalar-is-already-cropped-to-its-port-width
                            (word (acl2::tp-read (list bank) (acl2::tp-get :ram sampled) nil nil)))
                 (:instance s03-a-defined-named-scalar-is-already-cropped-to-its-port-width
                            (word (cadddr (acl2::s03-sampled-decoded-transaction rom sampled)))))
           :in-theory (union-theories '(s03-marked-scalar-agrees-p s03-sampled-source-cursor-aligned-p
                                        s03-clock-marks-use-the-same-decoded-instruction-as-the-reference-ram
                                        acl2::s14-marks-after-instruction
                                        s03-loghead-of-an-integer-fixed-value nth car-cons cdr-cons
                                        (:e natp) (:e <) (:e equal) (:e bitp))
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
