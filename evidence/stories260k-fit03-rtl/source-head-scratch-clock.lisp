(in-package "SV")
(include-book "source-head-memory-controls"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-head-contact-widths"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-scratch-memory"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund s03-physical-logit-row (row saved)
  (s260-memory-word 40 512 row (svex-env-lookup (s260-array-memory-key "logit") saved)))

(defund s03-physical-final-normalization-word (column saved)
  (s260-memory-word 16 64 column (svex-env-lookup (s260-array-memory-key "n") saved)))

(local (defthmd s03-projected-array-ports-use-the-same-measured-paths
  (equal (s260-port-values paths pre) (s03-measured-paths paths pre))
  :hints (("Goal" :induct (s03-measured-paths paths pre)
           :in-theory (enable s03-measured-paths s260-port-values)))))

(local (defthmd s03-the-head-scratch-decode-inputs-use-the-released-cursor-and-retire-controls
  (implies (and (s03-released-head-state-p pre pc age row column)
                (equal (s03-measured-paths *s03-head-physical-control-outputs* pre)
                       (list 1 0 retire retire row)))
    (equal (s03-measured-paths *s03-head-memory-control-input-paths* pre)
           (list pc age row column 1 retire)))
  :hints (("Goal"
           :in-theory (enable s03-released-head-state-p s03-head-contact s03-measured-paths)))))

(local (defthmd s03-the-compiled-scratch-state-bit-crops-provide-the-required-control-rails
  (implies (s03-four-state-words-fit-the-declared-widths-p *s03-head-contact-widths*
                                                         (s03-measured-paths *s03-head-width-paths* pre))
    (and (s03-bit-contact-components-fit-p "live" pre)
         (s03-bit-contact-components-fit-p "slow" pre)
         (s03-bit-contact-components-fit-p "final_age" pre)))
  :hints (("Goal"
           :in-theory (enable s03-four-state-words-fit-the-declared-widths-p s03-measured-paths
                              s03-bit-contact-components-fit-p s03-head-contact bitp)))))

(defthmd s03-the-physical-head-scratch-ports-follow-the-released-slot-coordinate
  (let ((pre (mv-nth 1 (s03-work-edge env))))
    (implies (and (s03-released-head-state-p pre pc age row column)
                  (or (equal pc 98) (equal pc 99))
                  (unsigned-byte-p 3 age) (unsigned-byte-p 9 row) (unsigned-byte-p 6 column)
                  (or (equal pc 99) (equal column 0)))
      (equal (s03-measured-paths *s03-head-memory-control-paths* pre)
             (s03-described-head-memory-ports pc age row column 1 (if (equal age 7) 1 0)))))
  :hints (("Goal"
           :use (stories260k-fit03-head-control-and-loop-probes-fit-their-four-state-widths
                 (:instance s03-the-compiled-scratch-state-bit-crops-provide-the-required-control-rails
                            (pre (mv-nth 1 (s03-work-edge env))))
                 s03-released-head-contacts-fix-the-retirement-clock
                 (:instance s03-the-head-scratch-decode-inputs-use-the-released-cursor-and-retire-controls
                            (pre (mv-nth 1 (s03-work-edge env))) (retire (if (equal age 7) 1 0)))
                 (:instance stories260k-fit03-the-measured-logit-head-reads-the-current-dot-and-activation-and-writes-only-the-dot
                            (live 1) (store (if (equal age 7) 1 0))))
           :in-theory (union-theories '(bitp (:e bitp) (:e equal)) (theory 'minimal-theory)))))

(local (defthmd s03-the-measured-head-port-tuple-includes-the-actual-logit-and-normalization-memory-controls
  (implies (equal (s03-measured-paths *s03-head-memory-control-paths* pre)
                  (list read row store write-row n-read column 0))
    (and (equal (s260-port-values (s260-array-port-paths "logit") pre)
                (list (s03-head-contact "logit_q" pre) read row store write-row (s03-head-contact "result" pre)))
         (equal (s260-port-values (s260-array-port-paths "n") pre)
                (list (s03-head-contact "n_q" pre) n-read column 0
                      (s03-head-contact "n_wa" pre) (s03-head-contact "result" pre)))))
  :hints (("Goal" :in-theory (enable s03-projected-array-ports-use-the-same-measured-paths
                                     s03-measured-paths s03-head-contact s260-array-port-paths
                                     (:e s260-array-fields) (:e s260-child-paths))))))

(local (defthmd s03-the-declared-array-indices-meet-the-actual-depths
  (implies (and (unsigned-byte-p 9 a) (unsigned-byte-p 6 b))
    (and (natp a) (< a 512) (natp b) (< b 64)))
  :hints (("Goal" :in-theory (enable natp unsigned-byte-p integer-range-p)))))

(local (defthm s03-a-physical-array-port-tuple-defines-all-six-contacts
  (implies (equal (s260-port-values paths pre) (list q re ra we wa value))
    (and (equal (car (s260-port-values paths pre)) q)
         (equal (cadr (s260-port-values paths pre)) re)
         (equal (caddr (s260-port-values paths pre)) ra)
         (equal (cadddr (s260-port-values paths pre)) we)
         (equal (car (cddddr (s260-port-values paths pre))) wa)
         (equal (cadr (cddddr (s260-port-values paths pre))) value)))
  :rule-classes ((:forward-chaining :trigger-terms ((s260-port-values paths pre))))))

(defthm stories260k-fit03-a-released-head-clock-updates-only-the-selected-dot-row-and-reads-its-saved-dot-and-activation
  (b* (((mv next pre post) (s03-work-edge env))
       (store (equal age 7))
       (read (and (equal pc 99) (equal age 0))))
    (implies (and (s03-released-head-state-p pre pc age row column)
                  (or (equal pc 98) (equal pc 99))
                  (unsigned-byte-p 3 age) (unsigned-byte-p 9 row) (unsigned-byte-p 6 column)
                  (or (equal pc 99) (equal column 0))
                  (unsigned-byte-p 9 logit-probe) (unsigned-byte-p 6 norm-probe))
      (and (equal (s03-physical-logit-row logit-probe next)
                  (if (and store (equal logit-probe row)) (4vec-zero-ext 40 (s03-head-contact "result" pre))
                    (s03-physical-logit-row logit-probe env)))
           (equal (s03-physical-final-normalization-word norm-probe next)
                  (s03-physical-final-normalization-word norm-probe env))
           (implies read
             (and (equal (s03-head-contact "logit_q" post) (s03-physical-logit-row row env))
                  (equal (s03-head-contact "n_q" post) (s03-physical-final-normalization-word column env)))))))
  :hints (("Goal"
           :use (s03-the-physical-head-scratch-ports-follow-the-released-slot-coordinate
                 (:instance s03-the-declared-array-indices-meet-the-actual-depths (a row) (b column))
                 (:instance s03-the-declared-array-indices-meet-the-actual-depths (a logit-probe) (b norm-probe))
                 (:instance s03-the-measured-head-port-tuple-includes-the-actual-logit-and-normalization-memory-controls
                            (pre (mv-nth 1 (s03-work-edge env))) (write-row row)
                            (row (if (equal pc 99) row 0)) (column (if (equal pc 99) column 0))
                            (read (if (and (equal pc 99) (equal age 0)) 1 0))
                            (n-read (if (and (equal pc 99) (equal age 0)) 1 0))
                            (store (if (equal age 7) 1 0)))
                 (:instance stories260k-fit03-an-observed-scratch-clock-reads-the-old-word-and-preserves-unwritten-rows
                            (row '("logit" 40 512 9)) (probe logit-probe))
                 (:instance stories260k-fit03-an-observed-scratch-clock-reads-the-old-word-and-preserves-unwritten-rows
                            (row '("n" 16 64 6)) (probe norm-probe)))
           :in-theory (union-theories '(s03-described-head-memory-ports s03-physical-logit-row
                                        s03-physical-final-normalization-word s03-head-contact
                                        (:e s260-array-q-key) (:e svar) (:e equal) (:e not) (:e <)
                                        (:e consp) (:e member-equal) s03-a-physical-array-port-tuple-defines-all-six-contacts (:e bitp)
                                        car-cons cdr-cons cons-equal)
                                      (theory 'minimal-theory))))
  :rule-classes nil)
