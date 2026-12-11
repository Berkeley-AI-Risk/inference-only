(in-package "SV")
(include-book "source-sampler-finished-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampler-terminal-selection"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "std/lists/last" :dir :system))

(defun s03-service-state-after-pins (pins prior common)
  (if (endp pins) prior
    (b* (((mv next & &) (s03-configured-source-edge prior (car pins) common)))
      (s03-service-state-after-pins (cdr pins) next common))))

(defthmd s03-last-sampler-history-record-reads-the-saved-state-after-the-pin-list
  (equal (car (last (s03-sampler-saved-state-history (append prefix (list pins)) prior common)))
         (s03-service-sampler-state
          (mv-nth 0 (s03-configured-source-edge (s03-service-state-after-pins prefix prior common) pins common))))
  :hints (("Goal" :induct (s03-service-state-after-pins prefix prior common)
           :in-theory (e/d (s03-service-state-after-pins s03-sampler-saved-state-history last)
                           (s03-configured-source-edge s03-service-sampler-state)))))

(defthm stories260k-fit03-measured-terminal-winner-equals-the-reference-token-after-the-3138-clock-sampler-run
  (b* ((history (append prefix (list pins)))
       (saved (s03-service-sampler-state prior))
       (boundary (s03-service-state-after-pins prefix prior common))
       ((mv & pre &) (s03-configured-source-edge boundary pins common)))
    (implies (and (equal (len prefix) 3137)
                  (s03-local-sampling-entry-p scores saved)
                  (s03-active-isolated-sampler-input-history-p
                   (s03-sampler-contact-history history prior common) saved)
                  (s03-measured-terminal-cdf-p (s03-cdf-from-observed-registers pre)))
      (equal (s03-measured-paths '("winner" "done") pre)
             (list (car (acl2::ts-sample (s03-signed-score-words scores) acl2::*s03-source-sampling-image*
                                       (list (nth 13 saved) (nth 14 saved))))
                   1))))
  :hints (("Goal"
           :use (s03-last-sampler-history-record-reads-the-saved-state-after-the-pin-list
                 (:instance stories260k-fit03-3138-released-active-source-edges-give-the-reference-token-from-a-prepared-score-bank
                            (pins (append prefix (list pins))))
                 (:instance stories260k-fit03-the-live-terminal-winner-is-the-actual-next-saved-selected-token
                            (prior (s03-service-state-after-pins prefix prior common))))
           :in-theory (e/d (s03-configured-source-edge)
                           (s03-source-edge s03-source-edge-environment s03-measured-paths
                            s03-service-state-after-pins s03-sampler-contact-history
                            s03-sampler-saved-state-history s03-service-sampler-state
                            s03-active-isolated-sampler-input-history-p s03-local-sampling-entry-p
                            s03-measured-terminal-cdf-p s03-cdf-from-observed-registers
                            acl2::ts-sample s03-signed-score-words))))
  :rule-classes nil)

(defthm stories260k-fit03-the-3138-clock-sampler-run-commits-the-reference-token-to-the-physical-tape
  (b* ((common (s260-source-configuration))
       (history (append prefix (list pins)))
       (saved (s03-service-sampler-state prior))
       (boundary (s03-service-state-after-pins prefix prior common))
       (env (s03-source-edge-environment boundary pins common))
       ((mv & pre post) (s03-work-edge env))
       (cdf (s03-cdf-from-observed-registers (mv-nth 1 (s03-source-edge env))))
       (tape (s03-measured-tape-primitive-inputs pre))
       (length (svex-env-lookup "length" pre))
       (read (svex-env-lookup "re" tape))
       (pos (svex-env-lookup "pos" tape))
       (token (car (acl2::ts-sample (s03-signed-score-words scores) acl2::*s03-source-sampling-image*
                                   (list (nth 13 saved) (nth 14 saved))))))
    (implies (and (equal (len prefix) 3137)
                  (s03-local-sampling-entry-p scores saved)
                  (s03-active-isolated-sampler-input-history-p
                   (s03-sampler-contact-history history prior common) saved)
                  (s03-measured-terminal-cdf-p cdf)
                  (bitp (car pins)) (bitp (cadr pins)) (unsigned-byte-p 11 probe)
                  (unsigned-byte-p 8 length) (bitp read)
                  (implies (equal read 1) (unsigned-byte-p 7 pos)))
      (equal (s260-physical-tape-word probe (car (s03-measured-paths *s03-tape-next-ports* post)))
             (if (equal probe length) token
               (s260-physical-tape-word probe (svex-env-lookup "ram" tape))))))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-measured-terminal-winner-equals-the-reference-token-after-the-3138-clock-sampler-run
                            (common (s260-source-configuration)))
                 (:instance stories260k-fit03-terminal-cdf-clocks-its-selected-token-into-the-physical-tape
                            (prior (s03-service-state-after-pins prefix prior (s260-source-configuration))))
                 (:instance s03-finished-selected-field-is-the-observed-cdf-choice
                            (env (s03-source-edge-environment
                                  (s03-service-state-after-pins prefix prior (s260-source-configuration))
                                  pins (s260-source-configuration)))))
           :in-theory (union-theories '(s03-configured-source-edge cons-equal car-cons cdr-cons)
                                      (theory 'minimal-theory))))
  :rule-classes nil)
