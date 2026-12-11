(in-package "SV")
(include-book "source-layer-normalization-scalar-retirement"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-activation-bank"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-execution-ports"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(local (defthmd s03-the-physical-gain-divide-and-saturate-stores-keep-the-defined-denominator
  (b* (((mv next pre &) (s03-work-edge (s03-source-edge-environment prior pin common)))
       (den (nth 1 (s03-normalization-scalars t prior))))
    (implies (and (member-equal (s03-head-contact "pc" pre) '(6 7 8 9 63 64 65 66))
                  (bitp (s03-head-contact "store" pre)) (unsigned-byte-p 48 den))
      (equal (nth 1 (s03-normalization-scalars t next)) den)))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-layer-normalization-retirement-writes-only-the-decoded-physical-scalar (pins pin)))
           :in-theory (e/d (member-equal nth 4vec-concat 4vec->upper 4vec->lower 2vec-p 2vec->val 4vec
                            logapp acl2::loghead-identity)
                           (s03-normalization-scalars s03-work-edge svex-env-lookup mv-nth))
           :do-not-induct t))))

(defthm stories260k-fit03-the-released-layer-gain-division-and-saturation-clocks-preserve-the-saved-denominator-and-activation-bank
  (b* (((mv next pre &) (s03-work-edge (s03-source-edge-environment prior pin common)))
       (cursor (list 1 0 pc age lane 0 0 ell pos limit))
       (den (nth 1 (s03-normalization-scalars t prior))))
    (implies (and (member-equal pc '(6 7 8 9 63 64 65 66)) (s14-progress-domain cursor)
                  (equal (s03-pre-head-saved-cursor prior) cursor)
                  (unsigned-byte-p 6 lane) (unsigned-byte-p 6 probe) (unsigned-byte-p 48 den)
                  (equal (car pin) 1) (equal (s03-head-contact "cancel" pre) 0))
      (and (equal (nth 1 (s03-normalization-scalars t next)) den)
           (equal (s03-physical-pre-normalization-x-word probe next)
                  (s03-physical-pre-normalization-x-word probe prior)))))
  :hints (("Goal"
           :use (s03-the-physical-gain-divide-and-saturate-stores-keep-the-defined-denominator
                 (:instance s03-a-progress-cursor-has-the-canonical-word-widths
                            (cursor (list 1 0 pc age lane 0 0 ell pos limit)))
                 (:instance stories260k-fit03-every-released-live-pre-head-clock-exposes-its-decoded-operation-and-actual-execution-contacts
                            (i lane) (j 0) (k 0))
                 (:instance stories260k-fit03-the-live-pre-head-activation-bank-reads-and-writes-only-the-selected-lanes
                            (pins pin) (column 0)
                            (store (if (equal age (if (member-equal (car (s14-progress-decode pc pos)) '(9 11)) 127 7)) 1 0))))
           :in-theory (set-difference-theories
                        (union-theories '(len true-listp nth car-cons cdr-cons member-equal
                                          (:e unsigned-byte-p) (:e bitp) (:e equal) (:e zp) (:e <) (:e binary-+))
                                        (theory 'minimal-theory)) '(mv-nth))
           :do-not-induct t))
  :rule-classes nil)
