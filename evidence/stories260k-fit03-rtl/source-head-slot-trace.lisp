(in-package "SV")
(include-book "source-head-slot-retirement"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampler-result-commit"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(defun s03-head-work-observations (pins prior common)
  (if (endp pins) nil
    (b* (((mv next pre &) (s03-work-edge (s03-source-edge-environment prior (car pins) common))))
      (cons pre (s03-head-work-observations (cdr pins) next common)))))

(local (defthmd s03-configured-service-step-is-the-state-from-the-work-edge
  (equal (mv-nth 0 (s03-configured-source-edge prior pins common))
         (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior pins common))))
  :hints (("Goal"
           :use ((:instance s03-work-projection-preserves-the-source-state (env (s03-source-edge-environment prior pins common))))
           :in-theory (union-theories '(s03-configured-source-edge) (theory 'minimal-theory))))))

(local (defthmd s03-select-an-entry-from-a-constructed-pin-list
  (and (equal (nth index (cons first rest))
              (if (zp index) first (nth (1- index) rest)))
       (equal (mv-nth index (cons first rest))
              (if (zp index) first (mv-nth (1- index) rest))))
  :hints (("Goal" :in-theory (enable nth mv-nth)))))

(local (defthmd s03-the-explicit-trace-of-eight-clocks-has-the-same-projections-as-the-tied-mac-slot
  (let ((pins (list p0 p1 p2 p3 p4 p5 p6 p7)) (common (s260-source-configuration)))
    (and (equal (s03-head-work-observations pins prior common) (s03-tied-logit-slot-observations prior pins))
         (equal (s03-service-state-after-pins pins prior common)
                (mv-nth 0 (s03-trained-work-edge (s03-tied-logit-slot-retire-state prior pins) p7)))))
  :hints (("Goal"
           :do-not '(preprocess)
           :in-theory (set-difference-theories
                       (union-theories '(s03-head-work-observations s03-service-state-after-pins s03-tied-logit-slot-observations
                                         s03-tied-logit-slot-issue-state s03-tied-logit-slot-add-state
                                         s03-tied-logit-slot-hold-state s03-tied-logit-slot-retire-state
                                         s03-tied-logit-fetch-window s03-tied-logit-issue-clock-window
                                         s03-trained-work-edge s03-configured-service-step-is-the-state-from-the-work-edge
                                         s03-select-an-entry-from-a-constructed-pin-list endp atom
                                         (:e zp) (:e binary-+) (:e consp) car-cons cdr-cons)
                                       (theory 'minimal-theory))
                       '((:definition nth) (:definition mv-nth)))))))

(local (defthmd s03-a-pin-list-of-length-eight-is-the-list-of-its-eight-pin-pairs
  (implies (and (true-listp pins) (equal (len pins) 8))
    (equal (list (nth 0 pins) (nth 1 pins) (nth 2 pins) (nth 3 pins)
                 (nth 4 pins) (nth 5 pins) (nth 6 pins) (nth 7 pins))
           pins))
  :hints (("Goal" :in-theory (enable len nth true-listp)))))

(defthm stories260k-fit03-eight-configured-source-clocks-with-released-coordinates-retire-one-exact-tied-logit-mac
  (b* ((common (s260-source-configuration))
       (dot (s03-physical-logit-row row prior))
       (weight (loghead 10 (nth (+ (* 64 row) col) (s260-trained-rom-words :weights))))
       (activation (s03-physical-final-normalization-word col prior))
       (sum (loghead 40 (+ (logext 40 dot) (* (logext 10 weight) (logext 16 activation))))))
    (implies (and (true-listp pins) (equal (len pins) 8)
                  (s03-released-tied-logit-observations-p (s03-head-work-observations pins prior common) 0 row col)
                  (unsigned-byte-p 40 dot) (unsigned-byte-p 16 activation))
      (equal (s03-physical-logit-row row (s03-service-state-after-pins pins prior common)) sum)))
  :hints (("Goal"
           :use (s03-a-pin-list-of-length-eight-is-the-list-of-its-eight-pin-pairs
                 (:instance s03-the-explicit-trace-of-eight-clocks-has-the-same-projections-as-the-tied-mac-slot
                            (p0 (nth 0 pins)) (p1 (nth 1 pins)) (p2 (nth 2 pins)) (p3 (nth 3 pins))
                            (p4 (nth 4 pins)) (p5 (nth 5 pins)) (p6 (nth 6 pins)) (p7 (nth 7 pins)))
                 stories260k-fit03-a-complete-released-tied-logit-slot-retires-the-mac-of-the-physical-fetched-words)
           :in-theory (theory 'minimal-theory)))
  :rule-classes nil)
