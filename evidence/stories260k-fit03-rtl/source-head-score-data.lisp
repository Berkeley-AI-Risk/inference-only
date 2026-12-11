(in-package "SV")
(include-book "source-head-mac-data"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-score-clock"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-work-contact-projection"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-measured-tied-mac-result-mux-reads-the-saved-arithmetic-word
  (implies (and (equal (s03-measured-paths *s03-tied-logit-pipeline-controls* pre) (list issue 1 1 6 1 age))
                (equal (s03-measured-paths *s03-head-mac-saved-paths* pre) saved))
    (equal (s03-measured-paths (s260-pipeline-inputs :result) pre)
           (list 6 (nth 7 saved) (s03-head-contact "quotient" pre)
                 (s03-head-contact "root_value" pre) (nth 8 saved))))
  :hints (("Goal"
           :in-theory (enable s03-measured-paths s03-head-contact s260-pipeline-inputs nth)))))

(local (defthmd s03-a-projected-core-result-singleton-defines-the-head-result-word
  (implies (equal (s03-measured-paths '(("core" . "result")) pre) (list value))
    (equal (s03-head-contact "result" pre) value))
  :hints (("Goal" :in-theory (enable s03-measured-paths s03-head-contact)))))

(defthmd s03-the-released-tied-logit-result-is-the-saved-mac-register
  (b* ((env (s03-source-edge-environment prior pins common))
       (pre (mv-nth 1 (s03-work-edge env)))
       (saved (s03-physical-head-mac-registers prior))
       (mac (nth 7 saved)))
    (implies (and (s03-released-tied-logit-clock-p pre age row col) (unsigned-byte-p 64 mac))
      (equal (s03-head-contact "result" pre) mac)))
  :hints (("Goal"
           :use (stories260k-fit03-the-head-mac-inputs-and-intermediates-are-the-physical-saved-registers-around-each-edge
                 (:instance s03-released-tied-logit-clock-has-the-active-pipeline-controls
                            (env (s03-source-edge-environment prior pins common)))
                 (:instance s03-measured-tied-mac-result-mux-reads-the-saved-arithmetic-word
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common))))
                            (saved (s03-physical-head-mac-registers prior)) (issue (if (equal age 2) 1 0)))
                 (:instance stories260k-fit03-measured-mac-result-is-the-saved-mac-word
                            (env (s03-source-edge-environment prior pins common))
                            (mac (nth 7 (s03-physical-head-mac-registers prior)))
                            (quotient (s03-head-contact "quotient" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                            (root (s03-head-contact "root_value" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                            (simple (nth 8 (s03-physical-head-mac-registers prior))))
                 (:instance s03-a-projected-core-result-singleton-defines-the-head-result-word
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common))))
                            (value (nth 7 (s03-physical-head-mac-registers prior)))))
           :in-theory (union-theories '((:e s260-pipeline-outputs)) (theory 'minimal-theory)))))

(local (defthmd s03-the-final-column-at-retirement-gives-the-score-cut-operands
  (implies (and (s03-released-tied-logit-clock-p pre 7 row 63)
                (equal (s03-measured-paths *s03-head-physical-control-outputs* pre) (list 1 0 1 1 row))
                (equal (s03-head-contact "result" pre) mac))
    (equal (s03-measured-paths *s03-core-score-contacts* pre) (list 1 99 63 row mac)))
  :hints (("Goal"
           :in-theory (enable s03-released-tied-logit-clock-p s03-released-head-state-p s03-head-contact s03-measured-paths)))))

(defthm stories260k-fit03-a-released-final-logit-column-sends-the-saved-mac-word-to-the-sampler
  (b* ((env (s03-source-edge-environment prior pins common))
       (pre (mv-nth 1 (s03-work-edge env)))
       (mac (nth 7 (s03-physical-head-mac-registers prior))))
    (implies (and (s03-released-tied-logit-clock-p pre 7 row 63) (unsigned-byte-p 64 mac)
                  (s03-bit-contact-components-fit-p "live" pre)
                  (s03-bit-contact-components-fit-p "slow" pre)
                  (s03-bit-contact-components-fit-p "final_age" pre))
      (equal (s03-measured-paths '("score_write" "score_index" "score") (mv-nth 1 (s03-source-edge env)))
             (list 1 row (loghead 40 mac)))))
  :hints (("Goal"
           :use ((:instance s03-the-released-tied-logit-result-is-the-saved-mac-register (age 7) (col 63))
                 (:instance s03-released-head-contacts-fix-the-retirement-clock
                            (env (s03-source-edge-environment prior pins common)) (pc 99) (age 7) (column 63))
                 (:instance s03-the-final-column-at-retirement-gives-the-score-cut-operands
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common))))
                            (mac (nth 7 (s03-physical-head-mac-registers prior))))
                 (:instance stories260k-fit03-work-observer-preserves-measured-contacts-on-both-clock-phases
                            (env (s03-source-edge-environment prior pins common)) (paths *s03-core-score-contacts*))
                 (:instance stories260k-fit03-source-score-pins-carry-the-retiring-logit-word-and-index
                            (env (s03-source-edge-environment prior pins common)) (store 1) (pc 99) (column 63)
                            (result (nth 7 (s03-physical-head-mac-registers prior)))))
           :in-theory (e/d (s03-released-tied-logit-clock-p s03-known-measured-paths-p bitp bitops::unsigned-byte-p-incr)
                            (s03-work-edge s03-source-edge s03-source-edge-environment s03-head-contact s03-measured-paths
                             s03-released-head-state-p s03-bit-contact-components-fit-p s03-physical-head-mac-registers
                             loghead unsigned-byte-p integer-range-p))))
  :rule-classes nil)
