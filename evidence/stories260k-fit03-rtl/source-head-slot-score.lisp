(in-package "SV")
(include-book "source-head-slot-trace"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/take" :dir :system))

(local (defthmd s03-the-first-seven-clock-states-use-the-same-configured-source-successors
  (equal (mv-nth 0 (s03-configured-source-edge prior pins common))
         (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior pins common))))
  :hints (("Goal"
           :use ((:instance s03-work-projection-preserves-the-source-state (env (s03-source-edge-environment prior pins common))))
           :in-theory (union-theories '(s03-configured-source-edge) (theory 'minimal-theory))))))

(local (defthmd s03-the-last-two-list-selectors-reduce-on-a-constructed-pin-list
  (and (equal (nth index (cons first rest)) (if (zp index) first (nth (1- index) rest)))
       (equal (mv-nth index (cons first rest)) (if (zp index) first (mv-nth (1- index) rest))))
  :hints (("Goal" :in-theory (enable mv-nth nth)))))

(local (defthmd s03-the-seven-edge-prefix-and-eight-edge-observations-denote-the-explicit-clock-window
  (let ((pins (list p0 p1 p2 p3 p4 p5 p6 p7)) (common (s260-source-configuration)))
    (and (equal (s03-service-state-after-pins (take 7 pins) prior common) (s03-tied-logit-slot-retire-state prior pins))
         (equal (s03-head-work-observations pins prior common) (s03-tied-logit-slot-observations prior pins))
         (equal (s03-service-state-after-pins pins prior common)
                (mv-nth 0 (s03-trained-work-edge (s03-tied-logit-slot-retire-state prior pins) p7)))))
  :hints (("Goal"
           :do-not '(preprocess)
           :in-theory (set-difference-theories
                       (union-theories '(s03-head-work-observations s03-service-state-after-pins s03-tied-logit-slot-observations
                                         s03-tied-logit-slot-issue-state s03-tied-logit-slot-add-state
                                         s03-tied-logit-slot-hold-state s03-tied-logit-slot-retire-state
                                         s03-tied-logit-fetch-window s03-tied-logit-issue-clock-window
                                         s03-trained-work-edge s03-the-first-seven-clock-states-use-the-same-configured-source-successors
                                         s03-the-last-two-list-selectors-reduce-on-a-constructed-pin-list acl2::take-of-cons
                                         acl2::take-of-zero endp atom (:e zp) (:e binary-+) (:e consp) car-cons cdr-cons)
                                       (theory 'minimal-theory))
                       '((:definition nth) (:definition mv-nth)))))))

(local (defthmd s03-an-eight-clock-pin-window-is-the-list-of-its-individual-pin-pairs
  (implies (and (true-listp pins) (equal (len pins) 8))
    (equal (list (nth 0 pins) (nth 1 pins) (nth 2 pins) (nth 3 pins)
                 (nth 4 pins) (nth 5 pins) (nth 6 pins) (nth 7 pins)) pins))
  :hints (("Goal" :in-theory (enable len nth true-listp)))))

(defthm stories260k-fit03-the-final-released-tied-logit-slot-offers-its-exact-stored-row-word-to-the-sampler
  (let* ((common (s260-source-configuration))
         (before-last (s03-service-state-after-pins (take 7 pins) prior common))
         (last-pre (mv-nth 1 (s03-configured-source-edge before-last (nth 7 pins) common)))
         (after (s03-service-state-after-pins pins prior common)))
    (implies (and (true-listp pins) (equal (len pins) 8)
                  (s03-released-tied-logit-observations-p (s03-head-work-observations pins prior common) 0 row 63)
                  (unsigned-byte-p 40 (s03-physical-logit-row row prior))
                  (unsigned-byte-p 16 (s03-physical-final-normalization-word 63 prior)))
      (equal (s03-measured-paths '("score_write" "score_index" "score") last-pre)
             (list 1 row (s03-physical-logit-row row after)))))
  :hints (("Goal"
           :use (s03-an-eight-clock-pin-window-is-the-list-of-its-individual-pin-pairs
                 (:instance s03-the-seven-edge-prefix-and-eight-edge-observations-denote-the-explicit-clock-window
                            (p0 (nth 0 pins)) (p1 (nth 1 pins)) (p2 (nth 2 pins)) (p3 (nth 3 pins))
                            (p4 (nth 4 pins)) (p5 (nth 5 pins)) (p6 (nth 6 pins)) (p7 (nth 7 pins)))
                 (:instance stories260k-fit03-a-complete-released-tied-logit-slot-retires-the-mac-of-the-physical-fetched-words
                            (col 63)))
           :in-theory (theory 'minimal-theory)))
  :rule-classes nil)
