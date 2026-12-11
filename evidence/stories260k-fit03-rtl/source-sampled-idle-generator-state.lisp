(in-package "SV")
(include-book "source-sampled-idle-generator"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(include-book "source-observed-accesses" :dir :fit14-greedy-rtl
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-the-idle-generator-saved-probes-project-to-the-pre-clock
  (b* (((mv & pre &) (s03-work-edge (s03-source-edge-environment prior pins common))))
    (equal (s03-measured-paths *s03-sampler-seed-paths* pre)
           (s03-saved-seed-and-generator prior)))
  :hints (("Goal"
           :use ((:instance s03-a-checked-contact-projection-reads-prior-and-next-saved-state
                            (paths *s03-sampler-seed-paths*)))
           :in-theory (union-theories '(s03-saved-seed-and-generator (:e s03-contact-saved-state-check-p))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-generator-clock-inputs-read-the-command-phase-row-and-old-words
  (equal (s03-measured-paths *s03-seed-contact-input-paths* pre)
         (list* (s260-pin "rst_n" pre) (s260-pin "clear" pre)
                (s260-pin "seed_write" pre) (s260-pin "pending_seed" pre)
                (s260-pin '("sampler" . "phase") pre) (s260-pin '("sampler" . "row") pre)
                (s03-measured-paths *s03-sampler-seed-paths* pre)))
  :hints (("Goal"
           :in-theory (union-theories '(s03-measured-paths s260-pin car-cons cdr-cons (:e svar) (:e endp))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-measured-generator-words-are-their-four-word-list
  (let ((words (s03-measured-paths *s03-sampler-seed-paths* pre)))
    (equal (list (car words) (cadr words) (caddr words) (cadddr words)) words))
  :hints (("Goal"
           :in-theory (union-theories '(s03-measured-paths car-cons cdr-cons (:e endp))
                                      (theory 'minimal-theory))))))

(defthmd s03-on-a-released-idle-source-clock-the-physical-generator-saved-words-do-not-change
  (b* ((env (s03-source-edge-environment prior pins common))
       ((mv next pre &) (s03-work-edge env))
       (old (s03-saved-seed-and-generator prior)))
    (implies (and (equal (s260-pin "rst_n" pre) 1) (equal (s260-pin "clear" pre) 0)
                  (equal (s260-pin "seed_write" pre) 0) (equal (s260-pin '("sampler" . "phase") pre) 0)
                  (s03-seed-word-tuple-defined-p old))
      (equal (s03-saved-seed-and-generator next) old)))
  :hints (("Goal"
           :use (s03-the-idle-generator-saved-probes-project-to-the-pre-clock
                 (:instance s03-the-measured-generator-words-are-their-four-word-list
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                 (:instance s03-the-generator-clock-inputs-read-the-command-phase-row-and-old-words
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                 (:instance s03-the-released-idle-source-clock-preserves-the-saved-seed-and-generator
                            (payload (s260-pin "pending_seed" (mv-nth 1 (s03-work-edge
                                                         (s03-source-edge-environment prior pins common)))))
                            (row (s260-pin '("sampler" . "row") (mv-nth 1 (s03-work-edge
                                                         (s03-source-edge-environment prior pins common)))))
                            (seed-lo (car (s03-saved-seed-and-generator prior)))
                            (seed-hi (cadr (s03-saved-seed-and-generator prior)))
                            (lo (caddr (s03-saved-seed-and-generator prior)))
                            (hi (cadddr (s03-saved-seed-and-generator prior)))))
           :in-theory (union-theories '(s03-seed-word-tuple-defined-p) (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
