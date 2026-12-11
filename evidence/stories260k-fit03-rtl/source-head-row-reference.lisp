(in-package "SV")
(include-book "source-head-row-macs"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-head-tied-weight-image"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-reference-logit-row"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (in-theory (disable acl2::stories260k-fixed-rom (:e acl2::stories260k-fixed-rom)
                           s260-trained-rom-words (:e s260-trained-rom-words) acl2::tp-read)))

(local (defthmd s03-configured-work-edge-for-a-row-supplies-the-actual-next-state
  (equal (mv-nth 0 (s03-configured-source-edge prior pins common))
         (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior pins common))))
  :hints (("Goal" :use ((:instance s03-work-projection-preserves-the-source-state
                                   (env (s03-source-edge-environment prior pins common))))
           :in-theory (union-theories '(s03-configured-source-edge) (theory 'minimal-theory))))))

(local (defun s03-follow-each-configured-clock-of-a-tied-logit-slot (pins prior common age)
  (if (endp pins) (list prior age)
    (mv-let (next pre post) (s03-work-edge (s03-source-edge-environment prior (car pins) common))
      (declare (ignore pre post))
      (s03-follow-each-configured-clock-of-a-tied-logit-slot (cdr pins) next common (1+ age))))))

(defthmd s03-a-released-tied-logit-pin-prefix-preserves-every-final-normalization-word
  (implies (and (s03-released-tied-logit-observations-p (s03-head-work-observations pins prior common) age row col)
                (unsigned-byte-p 6 probe))
    (equal (s03-physical-final-normalization-word probe (s03-service-state-after-pins pins prior common))
           (s03-physical-final-normalization-word probe prior)))
  :hints (("Goal"
           :induct (s03-follow-each-configured-clock-of-a-tied-logit-slot pins prior common age)
           :in-theory (e/d (s03-head-work-observations s03-service-state-after-pins
                            s03-configured-work-edge-for-a-row-supplies-the-actual-next-state)
                           (s03-work-edge s03-source-edge-environment s03-physical-final-normalization-word
                            s03-configured-source-edge s03-released-head-state-p)))
          ("Subgoal *1/2"
           :use ((:instance stories260k-fit03-a-configured-head-clock-frames-normalization-and-all-unwritten-logit-rows
                            (pins (car pins)) (pc 99) (column col) (probe 0) (norm-col probe)))
           :in-theory (e/d (s03-released-tied-logit-clock-p s03-head-work-observations
                            s03-service-state-after-pins s03-released-tied-logit-observations-p
                            s03-configured-work-edge-for-a-row-supplies-the-actual-next-state)
                           (s03-work-edge s03-source-edge-environment s03-configured-source-edge
                            s03-physical-final-normalization-word s03-released-head-state-p
                            unsigned-byte-p integer-range-p)))))

(defun-sk s03-physical-normalization-matches-reference-p (prior normalized tape)
  (forall lane
    (implies (unsigned-byte-p 6 lane)
      (equal (s03-physical-final-normalization-word lane prior)
             (loghead 16 (acl2::tp-read (list :n lane) normalized (acl2::stories260k-fixed-rom) tape))))))

(local (defthmd s03-a-released-tied-logit-prefix-preserves-reference-activation-agreement
  (implies (and (s03-released-tied-logit-observations-p (s03-head-work-observations pins prior common) age row col)
                (s03-physical-normalization-matches-reference-p prior normalized tape))
    (s03-physical-normalization-matches-reference-p (s03-service-state-after-pins pins prior common) normalized tape))
  :hints (("Goal"
           :use ((:instance s03-a-released-tied-logit-pin-prefix-preserves-every-final-normalization-word
                            (probe (s03-physical-normalization-matches-reference-p-witness
                                     (s03-service-state-after-pins pins prior common) normalized tape)))
                 (:instance s03-physical-normalization-matches-reference-p-necc
                            (lane (s03-physical-normalization-matches-reference-p-witness
                                    (s03-service-state-after-pins pins prior common) normalized tape))))
           :expand ((s03-physical-normalization-matches-reference-p
                       (s03-service-state-after-pins pins prior common) normalized tape))
           :in-theory (theory 'minimal-theory)))))

(defthmd s03-the-physical-operand-vector-of-released-logit-slots-is-the-encoded-reference-vector
  (b* (((mv & operands released) (s03-run-configured-tied-logit-row slots prior row col))
       (terms (acl2::s14-project-terms (len slots) col :emb :n 0 row normalized (acl2::stories260k-fixed-rom) tape)))
    (implies (and released (unsigned-byte-p 9 row) (natp col) (<= (+ col (len slots)) 64)
                  (s03-physical-normalization-matches-reference-p prior normalized tape))
      (equal operands (s03-encode-reference-logit-operands terms))))
  :hints (("Goal" :induct (s03-run-configured-tied-logit-row slots prior row col)
           :in-theory (e/d (s03-run-configured-tied-logit-row acl2::s14-project-terms s03-encode-reference-logit-operands
                            len unsigned-byte-p integer-range-p)
                           (s03-physical-normalization-matches-reference-p s03-physical-final-normalization-word
                            s03-head-work-observations s03-released-tied-logit-observations-p
                            s03-service-state-after-pins s260-source-configuration)))
          ("Subgoal *1/2"
           :use ((:instance s03-a-released-tied-logit-prefix-preserves-reference-activation-agreement
                            (pins (car slots)) (age 0) (common (s260-source-configuration)))
                 (:instance s03-physical-normalization-matches-reference-p-necc (lane col))
                 (:instance stories260k-fit03-every-trained-tied-weight-image-word-matches-its-vocabulary-row-and-activation-column
                            (ram normalized))))))

(defthm stories260k-fit03-a-released-physical-vocabulary-row-starting-at-zero-stores-the-fixed-reference-logit
  (b* ((rom (acl2::stories260k-fixed-rom))
       (normalized (acl2::tp-run-plan (acl2::tp-rms :final :x 64 0 pos) ram rom tape))
       (result (acl2::tp-run-plan (take 6 (acl2::tp-head pos)) ram rom tape))
       ((mv last & released) (s03-run-configured-tied-logit-row slots prior row 0)))
    (implies (and (unsigned-byte-p 9 row) released (equal (len slots) 64)
                  (equal (s03-physical-logit-row row prior) 0)
                  (s03-physical-normalization-matches-reference-p prior normalized tape))
      (equal (logext 40 (s03-physical-logit-row row last)) (acl2::tp-read (list :logit row) result rom tape))))
  :hints (("Goal"
           :use ((:instance s03-the-physical-operand-vector-of-released-logit-slots-is-the-encoded-reference-vector
                            (col 0) (normalized (acl2::tp-run-plan (acl2::tp-rms :final :x 64 0 pos)
                                                                   ram (acl2::stories260k-fixed-rom) tape)))
                 (:instance stories260k-fit03-the-released-physical-logit-row-folds-the-actual-trained-lane-inputs-in-order
                            (col 0))
                 stories260k-fit03-the-sixty-four-tied-reference-macs-give-the-original-trained-vocabulary-logit)
           :in-theory (union-theories '(s03-reference-tied-logit-operand-words (:e unsigned-byte-p) (:e natp)
                                        (:e <) (:e not) (:e binary-+) (:e equal))
                                      (theory 'minimal-theory))))
  :rule-classes nil)
