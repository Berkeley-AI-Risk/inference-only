(in-package "SV")
(include-book "source-pre-head-projection-pipeline"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-projection-activation"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-fast-prefix"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-execution-ports"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthmd s03-the-projection-pc-set-is-within-the-pre-head
  (implies (s03-pre-head-projection-site-p pc) (< pc 98))
  :hints (("Goal" :in-theory (enable s03-pre-head-projection-site-p member-equal)))))

(local (defthmd s03-the-trained-projection-pipeline-ports-read-the-execution-and-live-age-contacts
  (implies (equal (s03-measured-paths *s03-head-memory-control-input-paths* pre) (list pc age i j 1 retire))
    (equal (s03-measured-paths *s03-tied-logit-pipeline-controls* pre)
           (list (s03-head-contact "issue" pre) (s03-head-contact "multiply" pre)
                 (s03-head-contact "use_w10" pre) (s03-head-contact "op" pre) 1 age)))
  :hints (("Goal"
           :in-theory (union-theories '(s03-measured-paths s03-head-contact car-cons cdr-cons cons-equal
                                        (:e svar) (:e endp))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defthmd s03-a-released-trained-projection-clock-exposes-the-actual-pipeline-and-store-contacts
  (b* (((mv & pre &) (s03-work-edge (s03-source-edge-environment prior pin common)))
       (cursor (list 1 0 pc age i j k ell pos limit))
       (decode (s14-progress-decode pc pos)))
    (implies (and (s14-progress-domain cursor) (equal (s03-pre-head-saved-cursor prior) cursor)
                  (s03-pre-head-projection-site-p pc)
                  (equal (car pin) 1) (equal (s03-head-contact "cancel" pre) 0))
      (and (equal (car decode) 6) (equal (nth 6 decode) 1)
           (s03-trained-projection-clock-controls-p pre age)
           (equal (s03-head-contact "store" pre) (if (equal age 7) 1 0)))))
  :hints (("Goal"
           :use (s03-the-projection-pc-set-is-within-the-pre-head
                 s03-the-pre-head-controller-enables-the-narrow-engine-exactly-at-the-seven-projection-sites
                 stories260k-fit03-every-released-live-pre-head-clock-exposes-its-decoded-operation-and-actual-execution-contacts
                 (:instance s03-a-progress-cursor-has-the-canonical-word-widths
                            (cursor (list 1 0 pc age i j k ell pos limit)))
                 (:instance s03-the-trained-projection-pipeline-ports-read-the-execution-and-live-age-contacts
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pin common))))
                            (retire (if (equal age 7) 1 0))))
           :in-theory (union-theories '(s03-pre-head-projection-site-p s03-trained-projection-clock-controls-p
                                        member-equal len true-listp nth car-cons cdr-cons
                                        (:e zp) (:e binary-+) (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t)))

(defun s03-trained-projection-prefix-controls-p (pins prior common age accumulator weight activation)
  (if (endp pins) t
    (b* (((mv & pre &) (s03-work-edge (s03-source-edge-environment prior (car pins) common)))
         ((mv next & &) (s03-configured-source-edge prior (car pins) common)))
      (and (s03-trained-projection-clock-controls-p pre age)
           (implies (equal age 2)
             (s03-trained-projection-issue-operands-match-p pre accumulator weight activation))
           (s03-trained-projection-prefix-controls-p (cdr pins) next common (1+ age)
                                                      accumulator weight activation)))))

(local (defthmd s03-the-next-projection-prefix-age-stays-within-the-nonretiring-range
  (implies (and (consp pins) (natp age) (<= 2 age) (<= (+ age (len pins)) 7))
    (and (< age 7) (natp (1+ age)) (<= 2 (1+ age)) (not (equal (1+ age) 2))
         (<= (+ (1+ age) (len (cdr pins))) 7)
         (equal (+ (1+ age) (len (cdr pins))) (+ age (len pins)))))
  :hints (("Goal" :in-theory (enable len)))))

(local (defthmd s03-the-projection-cursor-advances-before-retirement
  (b* ((cursor (list 1 0 pc age i j k ell pos limit))
       ((mv next & &) (s03-configured-source-edge prior pin common))
       ((mv & pre &) (s03-work-edge (s03-source-edge-environment prior pin common)))
       (after (list 1 0 pc (1+ age) i j k ell pos limit)))
    (implies (and (s14-progress-domain cursor) (equal (s03-pre-head-saved-cursor prior) cursor)
                  (< age 7) (s03-pre-head-projection-site-p pc)
                  (equal (car pin) 1) (equal (s03-head-contact "cancel" pre) 0))
      (and (equal (s03-pre-head-saved-cursor next) after) (s14-progress-domain after))))
  :hints (("Goal"
           :use (s03-the-projection-pc-set-is-within-the-pre-head
                 s03-a-released-trained-projection-clock-exposes-the-actual-pipeline-and-store-contacts
                 s03-before-fast-retirement-the-source-clock-keeps-the-instruction-and-determines-its-issue-bit)
           :in-theory (union-theories '(member-equal (:e equal)) (theory 'minimal-theory))
           :do-not-induct t))))

(local (defun s03-follow-a-trained-projection-prefix (pins prior common age)
  (if (endp pins) (list prior age)
    (b* (((mv next & &) (s03-configured-source-edge prior (car pins) common)))
      (s03-follow-a-trained-projection-prefix (cdr pins) next common (1+ age))))))

(defthmd s03-the-released-trained-projection-prefix-follows-the-actual-saved-cursor-and-pipeline-controls
  (b* ((cursor (list 1 0 pc age i j k ell pos limit))
       (end-age (+ age (len pins)))
       (after (list 1 0 pc end-age i j k ell pos limit))
       (next (s03-service-state-after-pins pins prior common))
       ((mv & pre &) (s03-work-edge (s03-source-edge-environment prior (car pins) common))))
    (implies (and (s14-progress-domain cursor) (equal (s03-pre-head-saved-cursor prior) cursor)
                  (s03-pre-head-projection-site-p pc) (natp age) (<= 2 age) (<= end-age 7)
                  (s03-released-uncancelled-core-pin-prefix-p pins prior common)
                  (implies (and (consp pins) (equal age 2))
                    (s03-trained-projection-issue-operands-match-p pre accumulator weight activation)))
      (and (equal (s03-pre-head-saved-cursor next) after) (s14-progress-domain after)
           (s03-trained-projection-prefix-controls-p pins prior common age accumulator weight activation))))
  :hints (("Goal"
           :induct (s03-follow-a-trained-projection-prefix pins prior common age)
           :in-theory (union-theories '(s03-trained-projection-prefix-controls-p s03-service-state-after-pins
                                        s03-released-uncancelled-core-pin-prefix-p endp len natp
                                        (:induction s03-follow-a-trained-projection-prefix)
                                        (:e equal) (:e <) (:e binary-+) (:type-prescription len)
                                        acl2::fix acl2::unicity-of-0 acl2::commutativity-of-+)
                                      (theory 'minimal-theory)))
          ("Subgoal *1/2"
           :expand ((s03-trained-projection-prefix-controls-p pins prior common age accumulator weight activation))
           :use (s03-the-next-projection-prefix-age-stays-within-the-nonretiring-range
                 (:instance s03-a-released-trained-projection-clock-exposes-the-actual-pipeline-and-store-contacts
                            (pin (car pins)))
                 (:instance s03-the-projection-cursor-advances-before-retirement (pin (car pins)))))))

(local (defthmd s03-each-trained-projection-work-clock-has-an-age-from-two-through-six
  (implies (and (natp age) (<= 2 age) (< age 7))
    (member-equal age '(2 3 4 5 6)))
  :hints (("Goal" :in-theory (enable natp member-equal)))))

(local (defthmd s03-a-controlled-projection-clock-preserves-the-next-pipeline-stage
  (b* (((mv next pre &) (s03-work-edge (s03-source-edge-environment prior pin common)))
       ((mv configured & &) (s03-configured-source-edge prior pin common)))
    (implies (and (natp age) (<= 2 age) (< age 7)
                  (integerp accumulator) (signed-byte-p 10 weight) (signed-byte-p 16 activation)
                  (s03-trained-projection-stage-p age prior accumulator weight activation)
                  (s03-trained-projection-clock-controls-p pre age)
                  (implies (equal age 2) (s03-trained-projection-issue-operands-match-p pre accumulator weight activation)))
      (and (s03-trained-projection-stage-p (1+ age) next accumulator weight activation)
           (s03-trained-projection-stage-p (1+ age) configured accumulator weight activation))))
  :hints (("Goal"
           :cases ((equal age 2) (equal age 3) (equal age 4) (equal age 5) (equal age 6))
           :use (s03-each-trained-projection-work-clock-has-an-age-from-two-through-six
                 (:instance s03-physical-work-and-configured-clocks-have-the-same-saved-successor (pins pin))
                 (:instance s03-the-trained-projection-issue-clock-latches-the-reference-operands (pins pin))
                 (:instance s03-the-trained-projection-product-clock-establishes-the-saved-product-stage (pins pin))
                 (:instance s03-the-trained-projection-add-clock-saves-the-exact-reference-accumulation (pins pin))
                 (:instance s03-a-trained-projection-hold-clock-preserves-its-previously-saved-result (pins pin)))
           :in-theory (union-theories '(natp member-equal (:e equal) (:e binary-+) (:e <))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defthmd s03-the-trained-projection-registers-follow-the-measured-prefix-to-the-exact-accumulated-value
  (implies (and (natp age) (<= 2 age) (<= (+ age (len pins)) 7)
                (integerp accumulator) (signed-byte-p 10 weight) (signed-byte-p 16 activation)
                (s03-trained-projection-stage-p age prior accumulator weight activation)
                (s03-trained-projection-prefix-controls-p pins prior common age accumulator weight activation))
    (s03-trained-projection-stage-p (+ age (len pins)) (s03-service-state-after-pins pins prior common)
                                    accumulator weight activation))
  :hints (("Goal"
           :induct (s03-trained-projection-prefix-controls-p pins prior common age accumulator weight activation)
           :in-theory (union-theories '(s03-trained-projection-prefix-controls-p s03-service-state-after-pins
                                        endp len natp (:e <) (:e binary-+) (:type-prescription len)
                                        acl2::fix acl2::unicity-of-0 acl2::commutativity-of-+)
                                      (theory 'minimal-theory)))
          ("Subgoal *1/2"
           :use (s03-the-next-projection-prefix-age-stays-within-the-nonretiring-range
                 (:instance s03-a-controlled-projection-clock-preserves-the-next-pipeline-stage (pin (car pins)))))))
