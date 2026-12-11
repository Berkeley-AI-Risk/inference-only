(in-package "SV")
(include-book "source-uncancelled-core-split"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-simple-hold-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/nthcdr" :dir :system))

(defthmd s03-a-nonempty-uncancelled-source-prefix-provides-the-first-measured-pin-and-successor
  (b* (((mv next pre &) (s03-work-edge (s03-source-edge-environment prior (car pins) common))))
    (implies (and (consp pins) (s03-released-uncancelled-core-pin-prefix-p pins prior common))
      (and (equal (caar pins) 1) (equal (s03-head-contact "cancel" pre) 0)
           (s03-released-uncancelled-core-pin-prefix-p (cdr pins) next common)
           (equal (s03-service-state-after-pins pins prior common)
                  (s03-service-state-after-pins (cdr pins) next common)))))
  :hints (("Goal"
           :use ((:instance s03-physical-work-and-configured-clocks-have-the-same-saved-successor (pins (car pins))))
           :expand ((s03-service-state-after-pins pins prior common)
                    (s03-released-uncancelled-core-pin-prefix-p pins prior common))
           :in-theory (union-theories '(endp) (theory 'minimal-theory))
           :do-not-induct t)))

(defthmd s03-a-single-uncancelled-source-pin-retires-at-the-measured-clock
  (b* (((mv next pre &) (s03-work-edge (s03-source-edge-environment prior (car pins) common))))
    (implies (and (true-listp pins) (equal (len pins) 1)
                  (s03-released-uncancelled-core-pin-prefix-p pins prior common))
      (and (equal (caar pins) 1) (equal (s03-head-contact "cancel" pre) 0)
           (equal next (s03-service-state-after-pins pins prior common)))))
  :hints (("Goal"
           :use s03-a-nonempty-uncancelled-source-prefix-provides-the-first-measured-pin-and-successor
           :cases ((consp pins) (consp (cdr pins)))
           :in-theory (e/d (len endp s03-service-state-after-pins)
                           (s03-work-edge s03-source-edge-environment s03-configured-source-edge))
           :do-not-induct t)))

(local (defthmd s03-an-eight-pin-source-slot-has-six-pins-after-the-two-fetch-clocks
  (implies (and (true-listp pins) (equal (len pins) 8))
    (and (consp pins) (consp (cdr pins)) (true-listp (cddr pins)) (equal (len (cddr pins)) 6)))
  :hints (("Goal" :cases ((consp pins) (consp (cdr pins))) :in-theory (enable len) :do-not-induct t))))

(defthmd s03-an-eight-pin-uncancelled-source-slot-splits-at-the-physical-issue-and-retirement-boundaries
  (b* ((fetch (car pins))
       (wait (cadr pins))
       (work (take 5 (cddr pins)))
       (tail (nthcdr 5 (cddr pins)))
       ((mv after-fetch fetch-pre &) (s03-work-edge (s03-source-edge-environment prior fetch common)))
       ((mv after-wait wait-pre &) (s03-work-edge (s03-source-edge-environment after-fetch wait common)))
       (before-retirement (s03-service-state-after-pins work after-wait common))
       ((mv next retire-pre &) (s03-work-edge
                                (s03-source-edge-environment before-retirement (car tail) common))))
    (implies (and (true-listp pins) (equal (len pins) 8)
                  (s03-released-uncancelled-core-pin-prefix-p pins prior common))
      (and (equal (car fetch) 1) (equal (s03-head-contact "cancel" fetch-pre) 0)
           (equal (car wait) 1) (equal (s03-head-contact "cancel" wait-pre) 0)
           (equal (len work) 5)
           (s03-released-uncancelled-core-pin-prefix-p work after-wait common)
           (equal (caar tail) 1) (equal (s03-head-contact "cancel" retire-pre) 0)
           (equal next (s03-service-state-after-pins pins prior common)))))
  :hints (("Goal"
           :use (s03-an-eight-pin-source-slot-has-six-pins-after-the-two-fetch-clocks
                 s03-a-nonempty-uncancelled-source-prefix-provides-the-first-measured-pin-and-successor
                 (:instance s03-a-nonempty-uncancelled-source-prefix-provides-the-first-measured-pin-and-successor
                            (pins (cdr pins))
                            (prior (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior (car pins) common)))))
                 (:instance s03-split-released-uncancelled-core-history-at-any-physical-prefix-length
                            (count 5) (pins (cddr pins))
                            (prior (mv-nth 0 (s03-work-edge (s03-source-edge-environment
                                     (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior (car pins) common)))
                                     (cadr pins) common)))))
                 (:instance s03-a-single-uncancelled-source-pin-retires-at-the-measured-clock
                            (pins (nthcdr 5 (cddr pins)))
                            (prior (s03-service-state-after-pins
                                     (take 5 (cddr pins))
                                     (mv-nth 0 (s03-work-edge (s03-source-edge-environment
                                       (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior (car pins) common)))
                                       (cadr pins) common))) common))))
           :in-theory (union-theories '((:e binary-+) (:e <) (:e natp) (:e equal) (:e unary--))
                                      (theory 'minimal-theory))
           :do-not-induct t)))
