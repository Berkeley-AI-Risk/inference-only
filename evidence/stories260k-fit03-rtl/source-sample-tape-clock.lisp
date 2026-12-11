(in-package "SV")
(include-book "source-terminal-tape"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampler-cross-clock"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-work-contact-projection"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defund s03-measured-terminal-cdf-p (inputs)
  (and (s03-cdf-live-edge-p inputs)
       (equal (svex-env-lookup (make-svar :name "row" :delay 1) inputs) 511)
       (unsigned-byte-p 39 (svex-env-lookup (make-svar :name "prefix" :delay 1) inputs))
       (unsigned-byte-p 31 (svex-env-lookup (make-svar :name "row_data" :delay 1) inputs))
       (unsigned-byte-p 40 (svex-env-lookup (make-svar :name "target_work" :delay 1) inputs))
       (unsigned-byte-p 9 (svex-env-lookup (make-svar :name "selected" :delay 1) inputs))))

(defund s03-terminal-cdf-choice (inputs)
  (let ((prefix (svex-env-lookup (make-svar :name "prefix" :delay 1) inputs))
        (mass (svex-env-lookup (make-svar :name "row_data" :delay 1) inputs))
        (target (svex-env-lookup (make-svar :name "target_work" :delay 1) inputs)))
    (if (acl2::ts-cdf-cross-p prefix mass target) 511
      (svex-env-lookup (make-svar :name "selected" :delay 1) inputs))))

(local (defthmd s03-terminal-cdf-choice-is-a-nine-bit-token
  (implies (s03-measured-terminal-cdf-p inputs)
    (unsigned-byte-p 9 (s03-terminal-cdf-choice inputs)))
  :hints (("Goal"
           :in-theory (union-theories '(s03-measured-terminal-cdf-p s03-terminal-cdf-choice (:e unsigned-byte-p))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-terminal-cdf-sets-measured-winner-and-done-together
  (let* ((pre (mv-nth 1 (s03-source-edge env)))
         (inputs (s03-cdf-from-observed-registers pre)))
    (implies (s03-measured-terminal-cdf-p inputs)
      (equal (s03-measured-paths '("winner" "done") pre) (list (s03-terminal-cdf-choice inputs) 1))))
  :hints (("Goal"
           :use (stories260k-fit03-physical-sampler-crossing-updates-the-cdf-and-exposes-the-winner)
           :in-theory (union-theories '(s03-measured-terminal-cdf-p s03-terminal-cdf-choice
                                       s03-measured-paths binary-append car-cons cdr-cons cons-equal
                                       (:e equal) (:e unsigned-byte-p) (:e not) (:e consp))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-terminal-cdf-done-and-winner-are-shared-probes
  (equal (s03-measured-paths '("winner" "done") (mv-nth 1 (s03-work-edge env)))
         (s03-measured-paths '("winner" "done") (mv-nth 1 (s03-source-edge env))))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-work-observer-preserves-measured-contacts-on-both-clock-phases
                            (paths '("winner" "done"))))
           :in-theory (union-theories '((:e s03-known-measured-paths-p)) (theory 'minimal-theory))))))

(local (defthmd s03-the-tape-mux-uses-the-expanded-winner-and-done
  (implies (equal (s03-measured-paths '("winner" "done") pre) (list selected 1))
    (let ((inputs (s03-terminal-tape-cut-inputs pre)))
      (and (equal (svex-env-lookup "winner" inputs) selected)
           (equal (svex-env-lookup "done" inputs) 1))))
  :hints (("Goal"
           :in-theory (enable s03-measured-paths s03-terminal-tape-cut-inputs svex-env-lookup svex-env-fix)))))

(local (defthmd s03-the-physical-tape-slot-is-the-measured-current-length
  (equal (svex-env-lookup "slot" (s03-measured-tape-primitive-inputs pre))
         (svex-env-lookup "length" pre))
  :hints (("Goal"
           :in-theory (enable s03-measured-tape-primitive-inputs s03-measured-paths svex-env-lookup svex-env-fix)))))

(defthm stories260k-fit03-terminal-cdf-clocks-its-selected-token-into-the-physical-tape
  (b* ((env (s03-source-edge-environment prior pins (s260-source-configuration)))
       ((mv & pre post) (s03-work-edge env))
       (cdf (s03-cdf-from-observed-registers (mv-nth 1 (s03-source-edge env))))
       (tape (s03-measured-tape-primitive-inputs pre))
       (length (svex-env-lookup "length" pre))
       (read (svex-env-lookup "re" tape))
       (pos (svex-env-lookup "pos" tape)))
    (implies (and (bitp (car pins)) (bitp (cadr pins)) (unsigned-byte-p 11 probe)
                  (s03-measured-terminal-cdf-p cdf)
                  (unsigned-byte-p 8 length) (bitp read)
                  (implies (equal read 1) (unsigned-byte-p 7 pos)))
      (equal (s260-physical-tape-word probe (car (s03-measured-paths *s03-tape-next-ports* post)))
             (if (equal probe length) (s03-terminal-cdf-choice cdf)
               (s260-physical-tape-word probe (svex-env-lookup "ram" tape))))))
  :hints (("Goal"
           :use (stories260k-fit03-physical-done-installs-the-selected-token-and-frames-the-tape
                 (:instance s03-terminal-cdf-sets-measured-winner-and-done-together
                            (env (s03-source-edge-environment prior pins (s260-source-configuration))))
                 (:instance s03-terminal-cdf-done-and-winner-are-shared-probes
                            (env (s03-source-edge-environment prior pins (s260-source-configuration))))
                 (:instance s03-the-physical-tape-slot-is-the-measured-current-length
                            (pre (mv-nth 1 (s03-trained-work-edge prior pins))))
                 (:instance s03-terminal-cdf-choice-is-a-nine-bit-token
                            (inputs (s03-cdf-from-observed-registers
                                      (mv-nth 1 (s03-source-edge
                                                  (s03-source-edge-environment prior pins (s260-source-configuration)))))))
                 (:instance s03-the-tape-mux-uses-the-expanded-winner-and-done
                            (pre (mv-nth 1 (s03-trained-work-edge prior pins)))
                            (selected (s03-terminal-cdf-choice
                                        (s03-cdf-from-observed-registers
                                         (mv-nth 1 (s03-source-edge
                                                     (s03-source-edge-environment prior pins (s260-source-configuration)))))))))
           :in-theory (union-theories '(s03-trained-work-edge) (theory 'minimal-theory))))
  :rule-classes nil)
