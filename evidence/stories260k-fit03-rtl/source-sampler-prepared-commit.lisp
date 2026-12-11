(in-package "SV")
(include-book "source-sampler-physical-terminal"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "std/lists/append" :dir :system))

(defthmd s03-source-sampling-release-extends-through-the-final-edge
  (equal (s03-released-uncleared-sampling-pin-prefix-p (append prefix (list pins)) prior common)
         (and (s03-released-uncleared-sampling-pin-prefix-p prefix prior common)
              (s03-release-sampling-without-clear-p
               (mv-nth 1 (s03-configured-source-edge (s03-service-state-after-pins prefix prior common) pins common)))))
  :hints (("Goal"
           :induct (s03-service-state-after-pins prefix prior common)
           :in-theory (enable s03-released-uncleared-sampling-pin-prefix-p s03-service-state-after-pins))))

(local (defthmd s03-one-more-pin-adds-one-clock-to-the-configured-history
  (equal (len (append prefix (list pins))) (1+ (len prefix)))
  :hints (("Goal" :in-theory (enable acl2::len-of-append)))))

(defthm stories260k-fit03-a-prepared-released-uncleared-sampling-run-commits-the-reference-token-to-the-physical-tape
  (b* ((common (s260-source-configuration))
       (history (append prefix (list pins)))
       (saved (s03-service-sampler-state prior))
       (boundary (s03-service-state-after-pins prefix prior common))
       (env (s03-source-edge-environment boundary pins common))
       ((mv & pre post) (s03-work-edge env))
       (tape (s03-measured-tape-primitive-inputs pre))
       (length (svex-env-lookup "length" pre))
       (read (svex-env-lookup "re" tape))
       (pos (svex-env-lookup "pos" tape))
       (token (car (acl2::ts-sample (s03-signed-score-words scores) acl2::*s03-source-sampling-image*
                                   (list (nth 13 saved) (nth 14 saved))))))
    (implies (and (equal (len prefix) 3137)
                  (s03-local-sampling-entry-p scores saved)
                  (equal (car (s03-head-saved-cursor prior)) 0)
                  (s03-released-uncleared-sampling-pin-prefix-p history prior common)
                  (bitp (car pins)) (bitp (cadr pins)) (unsigned-byte-p 11 probe)
                  (unsigned-byte-p 8 length) (bitp read)
                  (implies (equal read 1) (unsigned-byte-p 7 pos)))
      (equal (s260-physical-tape-word probe (car (s03-measured-paths *s03-tape-next-ports* post)))
             (if (equal probe length) token
               (s260-physical-tape-word probe (svex-env-lookup "ram" tape))))))
  :hints (("Goal"
           :use ((:instance s03-source-sampling-release-extends-through-the-final-edge
                            (common (s260-source-configuration)))
                 (:instance s03-a-prepared-source-sampler-prefix-establishes-an-active-run-with-a-3138-clock-budget
                            (pins (append prefix (list pins))) (common (s260-source-configuration)))
                 (:instance stories260k-fit03-the-last-sampling-edge-has-defined-physical-terminal-cdf-operands
                            (common (s260-source-configuration)))
                 stories260k-fit03-the-3138-clock-sampler-run-commits-the-reference-token-to-the-physical-tape)
           :in-theory (union-theories '(s03-configured-source-edge s03-one-more-pin-adds-one-clock-to-the-configured-history
                                        (:e binary-+) (:e <) (:type-prescription len))
                                      (theory 'minimal-theory))))
  :rule-classes nil)

(defthm stories260k-fit03-a-prepared-released-uncleared-sampling-run-drives-the-reference-winner-and-done
  (b* ((history (append prefix (list pins)))
       (saved (s03-service-sampler-state prior))
       (boundary (s03-service-state-after-pins prefix prior common))
       (pre (mv-nth 1 (s03-configured-source-edge boundary pins common)))
       (token (car (acl2::ts-sample (s03-signed-score-words scores) acl2::*s03-source-sampling-image*
                                   (list (nth 13 saved) (nth 14 saved))))))
    (implies (and (equal (len prefix) 3137)
                  (s03-local-sampling-entry-p scores saved)
                  (equal (car (s03-head-saved-cursor prior)) 0)
                  (s03-released-uncleared-sampling-pin-prefix-p history prior common))
      (equal (s03-measured-paths '("winner" "done") pre) (list token 1))))
  :hints (("Goal"
           :use (s03-source-sampling-release-extends-through-the-final-edge
                 (:instance s03-a-prepared-source-sampler-prefix-establishes-an-active-run-with-a-3138-clock-budget
                            (pins (append prefix (list pins))))
                 stories260k-fit03-the-last-sampling-edge-has-defined-physical-terminal-cdf-operands
                 stories260k-fit03-measured-terminal-winner-equals-the-reference-token-after-the-3138-clock-sampler-run)
           :in-theory (union-theories '(s03-one-more-pin-adds-one-clock-to-the-configured-history (:e binary-+) (:e <) (:type-prescription len))
                                      (theory 'minimal-theory))))
  :rule-classes nil)
